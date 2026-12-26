#!/usr/bin/env python3
# Copyright 2026 Open Rattle contributors
# SPDX-License-Identifier: Apache-2.0
"""How many of the AlgoVeri tasks does one language model prove in Rattle?

    python3 run.py --compiler ~/rattle-x86_64-linux --out ~/first-run --model NAME --model-command "COMMAND"

The model gets the contract of a function with the types and definitions for it, and no solution. It answers with the body and,
if it wants, helpers and proofs. An answer counts if `cargo rattle prove` proves it in the original files, together with a
program that calls the function, with nothing taken on trust, and if that program then ends with the right answer. Otherwise
the model is told what was wrong and answers again, by default until it gave 15. README.md says what the number doesn't show.

What a model wrote runs only in a container, with no network and nothing of this machine but the compiler package, which it
can't change. This needs Linux, Python 3.10 or newer and Docker or Podman, and the container needs Python 3.11 or newer.

Exit status: 0 if each task that was tried has a result. 2 if something broke: the model's command, the container, the prover,
a task that can't be proved as it stands. That is no failure of the model. The same command goes on from there.
"""
import argparse
import hashlib
import json
import os
import re
import shlex
import signal
import subprocess
import sys
import tempfile
import time
import uuid
from collections import Counter
from dataclasses import dataclass, replace
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
STEP_SECONDS, MODEL_SECONDS = 600, 3600  # for one step in the container, and for one answer of the model
MEMORY = "8g"
MOST = 20_000  # characters of what the tools say that the model gets to read about one answer
SAFE = ["--rm", "--cap-drop", "ALL", "--security-opt", "no-new-privileges", "-u", "1000:1000", "--pids-limit", "1024",
        "--network", "none", "-e", "HOME=/tmp"]  # as in tools/packages/crater.py
CARGO = ["python3", "-B", "/c/cargo-rattle"]
LIST = [*CARGO, "contracts", "--lib", "--message-format", "json"]
PROVE = [*CARGO, "prove", "--message-format", "json"]
EXAMPLE = ["target/prove/bin/example"]  # the program that `prove` made and proved
TACTIC = "pub from Rattle.core.specs.Lemmas.Auto use auto as default_tactic\n"
PARTS = {"body": "", "src/answer.rt": "", "specs/Answer.antt": "", "proofs/Invariants.antt": "", "proofs/Lib.antt": TACTIC}
OUT_OF_MEMORY = {**PARTS, "body": "{\n    std::alloc::out_of_memory()\n}"}  # it meets any contract, since a proof allows this end
BODY = "<body>"  # stands for the body in what the model sees
# Comments of Rattle and of AnTT. In a clause and in AnTT `--` starts one after a blank, and not after a tab.
RATTLE, ANTT = r"/\*[\s\S]*?\*/|//[^\n]*|(?<![^ \n])--[^\n]*", r"\{-[\s\S]*?-\}|(?<![^ \n])--[^\n]*"
MAIN = "#[unconfined]\nfn main() {\n    println!(\"{:?}\", CALL);\n}\n"

# What is said of an answer. Those that end in a colon go on with what the tools said.
PROVED = "proved"
FORM = "the answer is not in the form"
ESCAPED = "the answer changes more than its parts"
TRUST = "something is taken on trust"
LIMIT = "the tools met a limit or crashed"
PROGRAM = "the function is proved, but no program that calls it"
WRONG_END = "proved, but the example doesn't end with the right answer"
CODE = "the code doesn't compile: "
PROOFS = "the definitions or proofs don't compile: "
NO_INVARIANT = "a loop has no invariant"
GOALS = (  # by the goal's name (rattle/compiler/proving/derivation/README.md), the first that fits
    (r"(.+-)?requires(-.+)?", "open goal: what a called function requires"),
    (r"returns(-.+)?", "open goal: a clause of the contract"),
    (r"(overflow_|cast|nonzero_|in_bounds|shift).*", "open goal: an overflow, a division or an index"),
    (r"loop(-.+)?-(init|preserved)(-.+)?", "open goal: the invariant of a loop"),
    (r".+-(smaller|bounded|finite|settled|ends)(-.+)?", "open goal: a loop or a call ends"),
    (r".+-allowed", "open goal: no panic"), (r".*", "open goal: another"))

# Runs in the container. A limit of memory hits the compiler first, which needs the most, so this lives to say how each step ended.
IN_CONTAINER = r"""
import json, os, subprocess, sys
asked, done = json.load(sys.stdin), []
for name, text in asked["files"].items():
    path = os.path.join("/tmp/w", name)
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, "w", encoding="utf-8", newline="") as file:
        file.write(text)
for step in asked["steps"]:
    with open("/tmp/out", "w+b") as out, open("/tmp/err", "w+b") as err:
        try:
            status = subprocess.run(step, cwd="/tmp/w", stdin=subprocess.DEVNULL, stdout=out, stderr=err, timeout=asked["seconds"]).returncode
        except subprocess.TimeoutExpired:
            status = None
        out.seek(0), err.seek(0)
        done.append([status, out.read().decode("utf-8", "replace"), err.read().decode("utf-8", "replace")])
    if status != 0:
        break
print(json.dumps(done))
"""


class Broken(Exception):
    """Something that is no result of the model: the task, the tools or the model's command have to be mended first."""


TROUBLE = (Broken, OSError, ValueError, LookupError, TypeError)  # the others come from a file or a line that lacks something


# ---------------------------------------------------------------- the two programs that this starts

class Container:
    def __init__(self, docker, image, compiler, cpus):
        self.docker, self.image, self.compiler, self.cpus = shlex.split(docker), image, compiler, str(cpus)

    def run(self, files, *steps):
        """How each step ended, as [exit status or None if it didn't end, output, errors], up to the first that failed."""
        name = "algoveri-" + uuid.uuid4().hex[:12]
        command = [*self.docker, "run", "-i", "--name", name, *SAFE, "--cpus", self.cpus, "-m", MEMORY, "--memory-swap", MEMORY,
                   "--tmpfs", "/tmp:rw,exec,nosuid,size=2g", "-v", f"{self.compiler}:/c:ro", "-e", "RATTLE_COMPILER=/c",
                   "-e", "CARGO_RATTLE_PROVE_CACHE=0", self.image, "python3", "-I", "-c", IN_CONTAINER]
        asked = json.dumps({"files": files, "steps": steps, "seconds": STEP_SECONDS}).encode()
        try:
            ended = subprocess.run(command, input=asked, capture_output=True, timeout=STEP_SECONDS * len(steps) + 120)
            why = f"the container broke (exit status {ended.returncode}): {ended.stderr.decode('utf-8', 'replace')[-1000:]}"
            if ended.returncode in (125, 126, 127):  # it didn't start, whatever the answer is
                raise Broken(why)
            return json.loads(ended.stdout) if ended.returncode == 0 else [[None, "", why]]
        except ValueError:
            return [[None, "", why]]
        except BaseException as stop:  # too slow, or Ctrl+C: the container would go on without this
            subprocess.run([*self.docker, "kill", name], capture_output=True)
            if isinstance(stop, subprocess.TimeoutExpired):
                return [[None, "", "the container gave no answer"]]
            raise


def ask(command, prompt):
    """What the model's command prints for a prompt. It starts in an empty folder, so that there is no solution beside it."""
    with tempfile.TemporaryDirectory(prefix="model-") as empty, subprocess.Popen(
            shlex.split(command), cwd=empty, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE, start_new_session=True) as process:
        try:
            out, err = process.communicate(prompt.encode(), timeout=MODEL_SECONDS)
        except BaseException as why:
            os.killpg(process.pid, signal.SIGKILL)
            if isinstance(why, subprocess.TimeoutExpired):
                raise Broken(f"the model's command gave no answer in {MODEL_SECONDS} s") from None
            raise
    if process.returncode or not out.strip():
        raise Broken(f"the model's command ended with status {process.returncode} and {len(out)} bytes: {err.decode('utf-8', 'replace')[-1000:]}")
    return out.decode("utf-8", "replace")


# ---------------------------------------------------------------- what the model sees

@dataclass
class Task:
    name: str
    path: str        # of the function, as the compiler says it
    manifest: str    # Rattle.json, with a second crate for the example
    main: str        # the example, which no model gets to see
    prints: str
    before: str      # src/lib.rt up to the body
    after: str       # and from its end
    specs: str       # specs/Lib.antt
    around: list = None   # what the compiler says of all but the body, from the first try, which prepare() makes
    shown: "Task" = None  # the same task with the files as the model gets to read them. Those of this one decide

    def files(self, parts):
        return {**{name: parts[name] for name in PARTS if name != "body"}, "Rattle.json": self.manifest, "specs/Lib.antt": self.specs,
                "src/lib.rt": self.before + parts["body"] + self.after, "example/src/main.rt": self.main, "example/proofs/Lib.antt": TACTIC}

    def body(self, parts):
        """Where the body has to be in src/lib.rt, in bytes."""
        start = len(self.before.encode())
        return start, start + len(parts["body"].encode())


def cut_code(source, lines, path):
    """What SOURCE (bytes) holds before the body of the function at PATH and after it, without the other functions. LINES are the
    compiler's own list, so no parser of this script decides where a function ends, and all else stays as it is, comments too."""
    functions = [line for line in lines if line["reason"] == "function" and line["at"]["file"] == "src/lib.rt"]
    gone = [(f["at"]["byte_start"], f["at"]["byte_end"], b"") for f in functions if f["path"] != path]
    gone += [(f["body"]["byte_start"], f["body"]["byte_end"], b"\0") for f in functions if f["path"] == path]
    kept, end = b"", 0
    for start, stop, instead in sorted(gone):
        if start >= end:  # else it is inside one that is gone
            kept, end = kept + source[end:start] + instead, stop
    before, after = (kept + source[end:]).split(b"\0")
    return before.decode(), after.decode()


def without_comments(text, comment):
    """TEXT for the model to read. A line with nothing but comments goes. Any other comment leaves a blank, so that no words join.
    It is Broken if this can't be sure what a comment is: one in another, one after a quote on its line, or a mark that is left."""
    def blank(found):
        if found[0][:2] in ("/*", "{-") and found[0][:2] in found[0][2:] or re.search("[\"']", text[:found.start()].rpartition("\n")[2]):
            raise Broken(f"this can't be sure what is a comment here: {found[0][:100]}")
        return "\0"
    text = re.sub(comment, blank, text)
    text = re.sub(r"^[ \t]*\0[ \t\0]*(\n|\Z)", "", text, flags=re.M).replace("\0", " ")
    if left := re.search(r"(/\*|\*/|\{-|-\}|--).*", text):
        raise Broken(f"this can't be sure what is a comment here: {left[0][:100]}")
    return re.sub(r"\n{3,}", "\n\n", re.sub(r"[ \t]+$", "", text, flags=re.M)).strip() + "\n"


def definitions(text, names):
    """The imports of a file of definitions and the definitions of NAMES, for the model to read. A line that starts with no blank
    belongs to the name that comes first in it, and so do the lines with a blank after it."""
    chunks = []  # [name, text]
    for line in without_comments(text, ANTT).splitlines(keepends=True):
        if line[0] not in " \n":
            chunks.append([next((word for word in line.split() if word not in ("abbrev", "pub", "data", "record", "unfoldable", "instance")), ""), ""])
        chunks[-1][1] += line
    if missing := set(names) - {name for name, _ in chunks}:
        raise Broken(f"specs/Lib.antt has no {', '.join(sorted(missing))}, which tasks.json lists")
    return "".join(chunk for name, chunk in chunks if name in ("from", "use", *names)).strip() + "\n"


def prepare(name, entry, container):
    """A task, made of the original bytes, and the same as it is shown. Both are tried with a body that only runs out of memory, which has
    to be proved, and its example must not pass. So what is shown compiles with nothing missing, and the example is a valid call."""
    folder = ROOT / entry["package"]
    if [path.name for path in (folder / "specs").iterdir()] != ["Lib.antt"]:
        raise Broken("a package with more than specs/Lib.antt in specs/ is not supported yet")
    manifest = json.loads((folder / "Rattle.json").read_text(encoding="utf-8"))
    crate, = (name for name, about in manifest["crates"].items() if about["path"] == ".")
    path, source, specs = f"{crate}::{entry['function']}", (folder / "src/lib.rt").read_bytes(), (folder / "specs/Lib.antt").read_bytes().decode()
    listed, = container.run({"Rattle.json": json.dumps(manifest), "src/lib.rt": source.decode()}, LIST)
    good, lines = read(listed, "contracts-finished")
    asked = [facts(line) for line in lines if line.get("path") == path]
    if not good or len(asked) != 1:
        raise Broken(f"the compiler gives no list of the contracts with {path}:\n{tell(lines)}{listed[2][-1000:]}")
    if "total" not in asked[0]["marks"]:
        raise Broken(f"{path} is not `#[total]`, so `loop {{}}` would meet its contract")
    before, after = cut_code(source, lines, path)
    manifest["crates"]["example"] = {"path": "example", "deps": ["std", crate]}
    task = Task(name, path, json.dumps(manifest), MAIN.replace("CALL", entry["call"]), entry["prints"], before, after + "\nmod answer;\n",
                "pub mod Answer\n" + specs)
    lib = without_comments(task.before + BODY + task.after, RATTLE)
    if len(re.findall(r"\bfn\b", lib)) != 1:
        raise Broken("there is another function that the compiler's list doesn't have, such as one for tests only: not supported yet")
    before, _, after = lib.partition(BODY)
    task.shown = replace(task, before=before, after=after, specs="pub mod Answer\n\n" + definitions(specs, entry["definitions"]))
    for which, tried in ("shown", task.shown), ("proved", task):
        kind, told, more = judge(tried, OUT_OF_MEMORY, container)
        if kind != WRONG_END:
            raise Broken(f"what is {which} has to be proved with a body that only runs out of memory, and its example to fail: {kind}\n{told}{more}")
    if asked[0] not in task.around or task.around != task.shown.around:
        raise Broken("the contract is another one without the other functions and the comments: is there one inside a clause?")
    return task


def conversation(task, rounds, guide=""):
    """All that was said so far, as one text, so that the model's command needs no memory."""
    first, again = (HERE / "prompt.md").read_text(encoding="utf-8").split("\n---\n")
    fill = lambda text, **values: re.sub(r"\{\{(\w+)\}\}", lambda found: values[found[1]], text)  # noqa: E731
    (crate, _, function), lib = task.path.partition("::"), task.shown.before + BODY + task.shown.after
    said = [guide + fill(first, crate=crate, function=function.replace("impl-", ""), lib=lib.strip(), specs=task.shown.specs.strip())]
    return "\n".join(said + [fill(again, number=str(n), answer=r["answer"].strip(), told=r["told"].strip()) for n, r in enumerate(rounds, 1)])


# ---------------------------------------------------------------- what is said of an answer

def split_answer(answer):
    """The parts of an answer, or why it isn't in the form."""
    parts = {}
    for found in re.finditer(r"^### +(.*?) *\n(?:\s*^```[^\n]*\n(.*?)^``` *$)?", answer.replace("\r\n", "\n") + "\n", re.M | re.S):
        name, text = found[1].strip("`"), found[2]
        if name not in PARTS and text is None:
            continue  # a heading in what the model says besides
        if name not in PARTS:
            return f"`### {name}` is no part. The parts are {', '.join(PARTS)}."
        if name in parts:
            return f"The part `### {name}` is there twice."
        if text is None:
            return f"Right after the line `### {name}` there has to be one block between two lines of ```."
        parts[name] = text
    if not parts.get("body", "").strip():
        return "There is no part `### body`."
    return {**PARTS, **parts, "body": parts["body"].strip()}


def counts(line):
    """Whether a line of the tools is a goal or an error, and not a warning."""
    return line["reason"] == "goal" or line["reason"] == "error" and line["severity"] != "warning"


def read(step, last):
    """(True for a yes, False for a no, None for neither, the lines) of a step of `cargo rattle`, as rattle/docs/CONTRACTS-JSON.md and
    stack/cargo-rattle/PROVE-JSON.md have them. The last line has to be whole, and agree with the exit status and with the lines
    before it. Neither is a limit or a crash. A yes that isn't whole is Broken, and so is a prover that says that it can't start."""
    status, out, _ = step
    try:
        lines = [json.loads(line) for line in out.splitlines()]
        count = Counter(line["reason"] for line in lines)
        if any(line["version"] != 1 for line in lines):
            raise Broken("this can't read the lines of this compiler package: they have another version")
        if count[last] != 1 or lines[-1]["reason"] != last:
            return None, lines
        wrong = [line for line in lines if counts(line)]
        clauses = sum(not clause["inherited"] for line in lines if line["reason"] == "function" for clause in line["clauses"])
    except (ValueError, KeyError, TypeError):  # cut off, or no JSON
        return None, []
    end, whole = lines[-1], {"version": 1, "exit_status": status, "message": None, "errors": count["error"]}
    if end.get("verdict") == "failed":
        raise Broken(f"`cargo rattle prove` can't do its work: {end.get('message')}")
    whole |= ({"verdict": "refused" if status else "proved", "goals": count["goal"]} if last == "prove-finished" else
              {"crates": count["crate"], "types": count["type"], "functions": count["function"], "clauses": clauses})
    says = all(key in end and type(end[key]) is type(value) and end[key] == value for key, value in whole.items())
    if status == 0:  # a key that this doesn't know may take something back
        if wrong or not says or not whole.get("crates", 1) or set(end) - set(whole) - {"reason", "crate", "assumed", "assumed_may_lack"}:
            raise Broken(f"a step of `cargo rattle` ends with status 0, and not with the yes that its page describes: {json.dumps(end)}")
        return True, lines
    return False if status == 101 and wrong and says else None, lines


def facts(value):
    """A piece of the compiler's list without the places, and without `header`, which may hold comments before the first clause."""
    if isinstance(value, dict):
        return {key: facts(inner) for key, inner in value.items() if key not in ("at", "body", "header")}
    return [facts(inner) for inner in value] if isinstance(value, list) else value


def around(lines, body):
    """What the list says of the crate, such as its marks and the files that it reads, and of all in src/lib.rt but the body."""
    said = []
    for line in lines:
        if line["reason"] == "crate":
            said.append({key: line[key] for key in ("crate", "marks", "unconfined", "settings", "included_files")})
        elif line["reason"] == "function" or line["reason"] == "type" and line["at"]:  # a type of the library has no place
            at = line["at"]
            if at["file"] == "src/lib.rt" and not body[0] <= at["byte_start"] < at["byte_end"] <= body[1]:
                said.append(facts(line))
    return said


def judge(task, parts, container):
    """(what is said of an answer in the words above, what the model is told, more for the record)"""
    body = task.body(parts)
    listed, *done = container.run(task.files(parts), LIST, [*PROVE, "--jobs", container.cpus], EXAMPLE)
    good, lines = read(listed, "contracts-finished")
    if not good:
        return refused(good, lines, listed)
    proof = read(done[0], "prove-finished")  # before all else, since a prover that can't start is Broken whatever the answer is
    now = around(lines, body)
    task.around = now if task.around is None else task.around
    places = [line["body"] for line in lines if line.get("path") == task.path]
    if ([(at["file"], at["byte_start"], at["byte_end"]) for at in places if at] != [("src/lib.rt", *body)]
            or any(said not in now for said in task.around)):  # there may be more, such as a type that only a helper names
        return ESCAPED, "The body has to be one block, from its `{` to the `}` that closes it. No part may change what is around it or read a file.", ""
    if trusted := [line["path"] for line in lines if line["reason"] == "function" and line["implementation"] not in ("written", "required")]:
        return TRUST, f"Nothing may be taken on trust, and nobody proves what is said of {', '.join(trusted)}.", ""
    good, lines = proof
    if not good:
        return refused(good, lines, done[0])
    if lines[-1].get("assumed") or lines[-1].get("assumed_may_lack"):
        return TRUST, "Nothing may be taken on trust, and this proof rests on foreign functions, or may do so.", json.dumps(lines[-1])
    status, out, err = done[1]
    if status != 0 or out.strip() != task.prints:
        return WRONG_END, "The function is proved, but an example that calls it did not end with the right answer.", f"status {status}\n{out}{err}"
    return PROVED, "", ""


def judge_twice(task, parts, container):
    """judge(), and once more if the list or the proof came to no verdict, so that only a second time is the answer's doing. In between,
    the body that only runs out of memory has to be proved. If it isn't, the tools don't work, and nothing is said of the answer."""
    if (said := judge(task, parts, container))[0] != LIMIT:
        return said
    if (known := judge(task, OUT_OF_MEMORY, container))[0] != WRONG_END:
        raise Broken(f"the tools don't work any more: {known[0]}\n{known[2]}")
    return judge(task, parts, container)


def refused(good, lines, step):
    """What is said of an answer that got no yes, by a goal or an error. The model is told all of them, but for those of the example's
    crate, since they would show it the example."""
    own = [line for line in lines if line.get("crate") != "example"]
    if good is None:
        return LIMIT, f"The tools met a limit or crashed.\n{tell(own)}", f"status {step[0]}\n{step[2][-2000:]}"
    wrong = [line for line in own if counts(line)]
    if not wrong:
        return PROGRAM, "The function is proved, but a program that calls it is refused.", tell(lines)
    if any(paste["purpose"] == "invariants" for line in wrong for paste in line.get("paste", ())):
        return NO_INVARIANT, tell(own), ""
    first = wrong[0]
    if first["reason"] == "goal":
        return next(kind for name, kind in GOALS if re.fullmatch(name, first["name"])), tell(own), ""
    message = re.sub(r"\d+", "N", re.sub(r"`[^`]*`", "`_`", first["message"]))[:100]
    return (CODE if (first["file"] or "src/").startswith("src/") else PROOFS) + message, tell(own), ""


def tell(lines):
    """The compiler's goals and errors as text, cut off after MOST characters."""
    said = []
    for line in lines:
        if line["reason"] == "error":
            said.append(line["rendered"].rstrip())
        elif line["reason"] == "goal":
            goal = [f"goal {line['name']} of `{line['declaration']}` ({line['file']}, line {line['line']}): {line['message']}"]
            goal += [f"    {fact['name']} : {fact['text']}" for fact in line["facts"]] + [f"  -- {note}" for note in line["notes"]]
            goal += [line["broken_by"]["text"]] if line.get("broken_by") else []
            said.append("\n".join(goal + [f"  for {paste['file']}:\n{paste['text'].rstrip()}" for paste in line["paste"]]))
        elif line["reason"] == "unfold-suggestion":
            said.append(f"this answers the goal {line['name']} of `{line['declaration']}`, in {line['file']}:\n{line['text'].rstrip()}")
    text = "\n\n".join(said)
    return text if len(text) <= MOST else f"{text[:MOST]}\n(cut off here, {len(text) - MOST} characters are left out)"


# ---------------------------------------------------------------- a run, and its last lines

def done(rounds, run):
    """What was said of the last answer, if no other is wanted."""
    kind = rounds[-1].get("kind") if rounds else None
    return kind if kind == PROVED or len(rounds) >= run["rounds"] else None


def attempt(task, file, run, rounds, guide, container):
    """Asks for answers until one is proved or there were enough. Each is written down before it is judged, and one that has no result
    yet is judged before the model is asked again. A stop after the model printed and before that asks again: nobody saw that answer."""
    record = {"task": task.name, "run": run["date"], "prompt": conversation(task, [], guide), "rounds": rounds}
    while not done(rounds, run):
        if not rounds or "kind" in rounds[-1]:
            started = time.monotonic()
            answer = ask(run["model_command"], conversation(task, rounds, guide))
            rounds.append({"answer": answer, "model_seconds": round(time.monotonic() - started, 1)})
            write(file, record)
        started, parts = time.monotonic(), split_answer(rounds[-1]["answer"])
        kind, told, more = (FORM, parts, "") if isinstance(parts, str) else judge_twice(task.shown, parts, container)
        if kind == PROVED:  # with the files as the model sees them. The original ones decide, and their messages can name what is hidden
            kind, why, more = judge_twice(task, parts, container)
            told = why and "It is proved with the files as you see them, and refused with the whole ones, which have more definitions and comments."
            more = f"{why}\n{more}".strip()
        rounds[-1].update(kind=kind, told=told, more=more, tools_seconds=round(time.monotonic() - started, 1))
        write(file, record)
        print(f"{task.name}: answer {len(rounds)}: {kind} ({rounds[-1]['model_seconds']} s and {rounds[-1]['tools_seconds']} s)", flush=True)


def load(file, run):
    record = json.loads(file.read_text(encoding="utf-8")) if file.exists() else {"task": file.stem, "run": run["date"], "rounds": []}
    if (record["task"], record["run"]) != (file.stem, run["date"]):
        raise Broken(f"{file} is of the task {record['task']} in the run of {record['run']}, and not of this one")
    return record["rounds"]


def write(file, value):
    new = file.with_suffix(".new")
    new.write_text(json.dumps(value, indent=1, ensure_ascii=False) + "\n", encoding="utf-8")
    os.replace(new, file)


def summary(run, tasks):
    """The last lines, from what is written down of each task: {name: its rounds}."""
    ends = {name: done(rounds, run) for name, rounds in tasks.items()}
    left, proved = [name for name in tasks if not ends[name]], [len(rounds) for name, rounds in tasks.items() if ends[name] == PROVED]
    failed = [kind for kind in ends.values() if kind and kind != PROVED]
    given = f"the guide {run['guide']['file']} (SHA-256 {run['guide']['sha256']})" if run["guide"] else "no guide"
    part = [f"This is a part and no score. No result yet: {', '.join(left)}.", f"{run['model']}: {len(proved)} proved, {len(failed)} not proved"]
    lines = part if left else [f"{run['model']} proved {len(proved)} of {len(tasks)} tasks ({100 * len(proved) / len(tasks):.0f} %)"]
    lines[-1] += f", at most {run['rounds']} answers for each, {given}"
    lines += [f"  {count:3}  proved with answer {number}" for number, count in sorted(Counter(proved).items())]
    lines += [f"  {count:3}  not proved, last answer: {why}" for why, count in Counter(failed).most_common(5)]
    return "\n".join([*lines, "The model may have seen this repository, and with it the solutions, in its training.",
                      "Nobody judged whether a body is the algorithm that its task names, so compare with the paper's first number: all that was proved.",
                      f"The paper has 77 tasks and gives each in words too. Here there are {len(tasks)} tasks, without those words."])


def git(*words):
    """What Git says of this repository, or None without Git or a repository."""
    status, out = subprocess.getstatusoutput(shlex.join(["git", "-C", str(ROOT), *words]))
    return None if status else out


def about(args, compiler, tasks):
    """What a number hangs on. A folder holds the answers of one run, so all of this but the date has to stay the same."""
    changed, files = git("status", "--porcelain", "--untracked-files=no"), {HERE / name for name in ("run.py", "prompt.md", "tasks.json")}
    sha256 = lambda file: hashlib.sha256(Path(file).read_bytes()).hexdigest()  # noqa: E731
    files |= {ROOT / task["package"] / name for task in tasks.values() for name in ("Rattle.json", "src/lib.rt", "specs/Lib.antt")}
    return {"model": args.model, "model_command": args.model_command, "rounds": args.rounds,
            "guide": {"file": Path(args.guide).name, "sha256": sha256(args.guide)} if args.guide else None,
            "limits": {"cpus": args.cpus, "memory": MEMORY, "step_seconds": STEP_SECONDS, "model_seconds": MODEL_SECONDS, "told_characters": MOST},
            "compiler": (compiler / "VERSION").read_text(encoding="utf-8").splitlines(), "docker": args.docker, "image": args.image,
            "commit": git("rev-parse", "HEAD"), "changed_since": None if changed is None else changed.splitlines(),
            "sha256": {str(file.relative_to(ROOT)): sha256(file) for file in sorted(files)},
            "date": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())}


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--model", required=True, metavar="NAME", help="the exact name of the model, for the record")
    ap.add_argument("--model-command", required=True, metavar="COMMAND", help="reads a prompt and prints the answer. It is recorded, so put no key in it")
    ap.add_argument("--out", required=True, metavar="DIR", help="the record of this run. The same command goes on where it stopped")
    ap.add_argument("--compiler", metavar="DIR", default=os.environ.get("RATTLE_COMPILER"), help="the unpacked Linux package (default: $RATTLE_COMPILER)")
    ap.add_argument("--only", metavar="NAMES", help="these tasks, with commas between them")
    ap.add_argument("--guide", metavar="FILE", help="a text for the model to read first, such as stack/cargo-rattle/for-agents/GUIDE.md")
    ap.add_argument("--rounds", metavar="N", type=int, default=15, help="answers for each task at most (default: 15)")
    ap.add_argument("--docker", metavar="COMMAND", default="docker", help="the command that runs containers, such as podman (default: docker)")
    ap.add_argument("--image", metavar="NAME", default="python:3.12-slim", help="default: python:3.12-slim")
    ap.add_argument("--cpus", metavar="N", type=int, default=4, help="for the container (default: 4)")
    args = ap.parse_args(argv)
    try:
        if not (shlex.split(args.docker) and shlex.split(args.model_command) and args.rounds > 0 and args.cpus > 0):
            raise Broken("--docker and --model-command need a command, and --rounds and --cpus a number above 0")
        tasks, compiler = json.loads((HERE / "tasks.json").read_text(encoding="utf-8")), Path(args.compiler or "").expanduser().resolve()
        chosen = args.only.split(",") if args.only else list(tasks)
        if unknown := [name for name in chosen if name not in tasks]:
            raise Broken(f"no such task: {', '.join(unknown)}")
        if not (compiler / "prove").is_dir():
            raise Broken("say where the unpacked Linux package is, with --compiler or RATTLE_COMPILER")
        run, guide = about(args, compiler, tasks), Path(args.guide).read_text(encoding="utf-8") + "\n" if args.guide else ""
        Path(args.out).mkdir(parents=True, exist_ok=True)
        with open(Path(args.out) / "lock", "w", encoding="utf-8") as lock:  # for this process as long as it is open
            import fcntl  # Windows has none, and the tests of the rest run there too
            try:
                fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
            except BlockingIOError:
                raise Broken(f"another process works in {args.out}") from None
            return go(run, tasks, chosen, guide, Path(args.out), Container(args.docker, args.image, compiler, args.cpus))
    except TROUBLE as why:
        print(f"run.py: {type(why).__name__}: {why}\nThere is no score.", file=sys.stderr)
        return 2


def go(run, tasks, chosen, guide, out, container):
    """Does the run in the folder OUT, and gives the exit status. No model is asked before each task was tried."""
    if (out / "run.json").exists():
        now, run = run, json.loads((out / "run.json").read_text(encoding="utf-8"))
        if other := [key for key in now if key != "date" and now[key] != run.get(key)]:
            raise Broken(f"{out} holds a run with another {', '.join(other)}: take a new folder")
    write(out / "run.json", run)
    written, ready, status = lambda: {name: load(out / f"{name}.json", run) for name in tasks}, [], 0
    rounds = written()
    for name in (name for name in chosen if not done(rounds[name], run)):
        try:
            ready.append(prepare(name, tasks[name], container))
        except Broken as why:
            raise Broken(f"{name}: {why}") from None
        print(f"{name}: ready", flush=True)
    for task in ready:
        try:
            attempt(task, out / f"{task.name}.json", run, rounds[task.name], guide, container)
        except TROUBLE as why:
            print(f"run.py: {task.name}: {type(why).__name__}: {why}\nThis is no result. The same command goes on from here.", file=sys.stderr)
            status = 2
    print("\n" + summary(run, written()))  # a result that could not be written down is none
    return status


if __name__ == "__main__":
    sys.exit(main())
