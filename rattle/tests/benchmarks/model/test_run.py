# Copyright 2026 Open Rattle contributors
# SPDX-License-Identifier: Apache-2.0

"""run.py shows a model no solution, counts only what is proved and runs, and judges each answer that is written down.

`Cut` looks at what the model gets to see, `Read` at the lines of the tools. `Runs` starts run.py with a stand-in for the
container command and one for the model, both as processes, so that each way to cheat or to break goes through all of run.py.
`Compiler` uses real containers, if $RATTLE_COMPILER names an unpacked Linux package that has a `prove/` folder and
`cargo rattle contracts`. $CONTAINER is the command (default: docker) and $IMAGE the image. It takes about a quarter of an hour.

Run: python3 -B -m unittest discover -s rattle/tests/benchmarks/model -v
"""

import contextlib
import hashlib
import inspect
import io
import json
import os
import re
import shlex
import shutil
import sys
import tempfile
import time
import unittest
from pathlib import Path
from unittest import mock

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import run as R  # noqa: E402

TASKS = json.loads((HERE / "tasks.json").read_text(encoding="utf-8"))
REAL = R.ROOT / "rattle/tests/unproved/contract_list"  # a list that the real compiler writes: a test of its own keeps it true
SECRET = "not_for_the_model"
READY = {}  # the tasks that run.py prepared once, since that takes three containers for each


def read(path):
    return Path(path).read_text(encoding="utf-8")


def copy(folder):
    """A copy of the package to change, with this folder: (its root, the package)."""
    package = TASKS["bst_search"]["package"]
    shutil.copytree(R.ROOT / package, folder / package, ignore=shutil.ignore_patterns("target", "__pycache__"))
    return folder, folder / package


def listing(files, crate="algorithms"):
    """The lines of `cargo rattle contracts` for plain code, as rattle/docs/CONTRACTS-JSON.md says them: a stand-in for the compiler.
    FILES are the crate's .rt files by name. It knows functions at the top, in an `impl`, a body or an `extern` block, and enums."""
    lines, every = [], "\n".join(files.values())
    for file, text in files.items():
        plain = re.sub(r'//[^\n]*|/\*[\s\S]*?\*/|"(?:\\.|[^"\\])*"', lambda found: " " * len(found[0]), text)
        place = lambda start, end: {"file": file, "byte_start": len(text[:start].encode()), "byte_end": len(text[:end].encode())}  # noqa: E731

        def closing(start):
            depth = 0
            for i in range(start, len(plain)):
                depth += {"{": 1, "}": -1}.get(plain[i], 0)
                if depth == 0:
                    return i + 1
            raise ValueError("this block never ends")

        if file == "src/lib.rt":
            marks = [mark for mark in re.findall(r"^#!\[([^\]]*)\]", plain, re.M) if not mark.startswith("targets")]
            lines.append({"reason": "crate", "version": 1, "crate": crate, "marks": marks, "unconfined": False, "settings": {},
                          "included_files": re.findall(r'include_(?:str|bytes)!\("(.*?)"', every)})
        blocks = [(found.start(), closing(found.end() - 1), "linked" if found[1] == "Rattle" else "foreign")
                  for found in re.finditer(r'\bextern "(\w+)" \{', text)]
        impls = [(found.start(), closing(found.end() - 1), "impl-" + found[1]) for found in re.finditer(r"^impl (\w+) \{", plain, re.M)]
        outer = []
        for found in re.finditer(r"((?:#\[[^\]]*\]\s*)*)((?:pub(?:\([^)]*\))? |unsafe |safe )*)\bfn (\w+)", plain):
            at, clauses, body = found.end(), [], None
            while plain[(stop := min(i for i in (plain.find("{", at), plain.find(";", at)) if i >= 0))] == "{":
                clause = re.search(r"\b(requires|ensures|total_if)(\*?)\s*(\w*)\s*$", plain[at:stop])
                end = closing(stop)
                if not clause:
                    body = place(stop, end)
                    break
                clauses.append({"kind": clause[1], "name": clause[3] or None, "starred": bool(clause[2]), "text": text[stop + 1:end - 1].strip(),
                                "inherited": False, "at": place(at + clause.start(), end)})
                at = end
            else:
                end = stop + 1
            outer = [f for f in outer if f[1] > found.start()]
            around = [name for start, stop_, name in impls if start < found.start() < stop_] + [name + "::block-1" for name, _ in outer]
            path = "::".join([crate, *([file[4:-3]] if file != "src/lib.rt" else []), *around, found[3]])
            lines.append({"reason": "function", "version": 1, "name": found[3], "path": path, "at": place(found.start(), end), "body": body,
                          "header": re.split(r"\s+(?=requires|ensures|\{)", text[found.start(2):], maxsplit=1)[0],
                          "marks": re.findall(r"#\[(total|partial|never_panics|unconfined)\]", found[1]), "clauses": clauses,
                          "parameters": re.findall(r"\((.*?)\)", text[found.end():stop])[:1],
                          "implementation": next((kind for start, stop_, kind in blocks if start < found.start() < stop_), "written")})
            outer.append((found[3], end))
        for found in re.finditer(r"(?:#\[[^\]]*\]\s*)*(?:pub )?enum (\w+) ", plain):
            if any(re.search(rf"\b{found[1]}\b", line["header"]) for line in lines if line["reason"] == "function"):
                lines.append({"reason": "type", "version": 1, "name": found[1], "path": f"{crate}::{found[1]}",
                              "at": place(found.start(), closing(plain.index("{", found.end()))),
                              "owns": f"impl Owns for {found[1]} " in every})
    count = {reason: sum(line["reason"] == reason for line in lines) for reason in ("type", "function")}
    return lines + [{"reason": "contracts-finished", "version": 1, "crate": None, "crates": 1, "types": count["type"], "functions": count["function"],
                     "clauses": sum(len(line.get("clauses", ())) for line in lines), "errors": 0, "exit_status": 0, "message": None}]


class Yes:
    """A container in this process, whose prover says yes to anything and whose example prints PRINTS."""
    cpus = "4"

    def __init__(self, prints):
        self.prints = prints

    def run(self, files, *steps):
        lines = listing({name: text for name, text in files.items() if name.startswith("src/")})
        status = 133 if "out_of_memory" in files["src/lib.rt"] else 0
        return [*([0, "\n".join(map(json.dumps, said)), ""] for said in (lines, [END])), [status, self.prints, ""]][:len(steps)]


LISTING = inspect.getsource(listing)

# What stands for `docker`: it takes the files and steps from standard input, as the container does. An answer says in its last
# part what the prover says of it: `-- {"prove": [lines], "status": 101, "example": [0, "out", ""], "listed": {changes}}`. With
# "breaks" its container ends with that status, and with "stops" that is so from then on for any body, or the prover crashes for 0.
# "original" is a plan for the original files alone, which have a definition that isn't shown, and "once" is one for the first try.
CONTAINER = """
def note(name, text, how="w"):
    with open(os.path.join(FOLDER, name), how) as file:
        file.write(text)

if sys.argv[1] == "kill":
    note("killed", sys.argv[2])
    sys.exit()
asked = json.load(sys.stdin)
note("asked.jsonl", json.dumps([sys.argv[1:], asked]) + chr(10), "a")
files, done = asked["files"], []
code = {name: text for name, text in files.items() if name.startswith("src/")}
said = files.get("proofs/Lib.antt", "")
plan = json.loads(said[3:]) if said.startswith("-- {") else {}
plan = plan.get("original", plan) if "Least" in files.get("specs/Lib.antt", "") else plan
if "once" in plan and "tried" not in os.listdir(FOLDER):
    note("tried", "")
    plan = plan["once"]
if "stops" in plan and "stopped" not in os.listdir(FOLDER):
    note("down-" + str(plan["stops"]), "")
    note("stopped", "")
down = [int(name[5:]) for name in os.listdir(FOLDER) if name.startswith("down-")]
if "breaks" in plan or any(down):
    time.sleep(plan.get("sleeps", 0))
    status = max([plan.get("breaks", 0), *down])
    print('[[0, "", ""]]' if status else "[[0, ")
    sys.exit(status)
for step in asked["steps"]:
    if "contracts" in step:
        lines = [{**line, **plan.get("listed", {}).get(line["reason"], {})} for line in listing(code)]
        status = plan.get("list_status", 0)
    elif "prove" in step and down:
        lines, status = [], -9
    elif "prove" in step:
        lines, status = plan.get("prove", [END]), plan.get("status", 0)
    else:
        right = [task["prints"] for task in TASKS.values() if task["call"] in files["example/src/main.rt"]]
        lines, status = [], 133
        if "out_of_memory" not in code["src/lib.rt"]:
            status, *lines = plan.get("example", [0])
            lines = lines or right
    done.append([status, chr(10).join(line if isinstance(line, str) else json.dumps(line) for line in lines) + chr(10), ""])
    if status != 0:
        break
print(json.dumps(done))
"""

# What stands for a model: it keeps each prompt, and gives the next answer of its list.
MODEL = """
import os, sys, time
if os.listdir():
    sys.exit("this folder is not empty")
known = os.listdir(FOLDER)
number = sum(name.startswith("prompt-") for name in known)
with open(os.path.join(FOLDER, f"prompt-{number}"), "w") as file:
    file.write(sys.stdin.read())
last = sum(name.startswith("answer-") for name in known) - 1
with open(os.path.join(FOLDER, f"answer-{min(number, last)}"), newline="") as file:
    answer = file.read()
if answer.isdigit():  # seconds and a status
    time.sleep(int(answer) // 1000)
    sys.exit(int(answer) % 1000)
sys.stdout.reconfigure(newline="")
sys.stdout.write(answer)
"""

END = {"reason": "prove-finished", "version": 1, "verdict": "proved", "exit_status": 0, "goals": 0, "errors": 0, "message": None}


def error(file="src/lib.rt", message="`sorted` is not in scope", **more):
    return {"reason": "error", "version": 1, "crate": "algorithms", "severity": "error", "file": file, "line": 9, "message": message,
            "rendered": f"error: {message}", **more}


def goal(name, **more):
    return {"reason": "goal", "version": 1, "crate": "algorithms", "severity": "error", "declaration": "insertion_sort", "name": name, "file": "src/lib.rt",
            "line": 9, "message": "0 < n", "facts": [{"name": "args", "text": "n : N", "given": False}], "notes": ["no proof"], "paste": [], **more}


def answer(body="{\n    Vec::new()\n}", rt=None, **plan):
    parts = {"body": body, "src/answer.rt": rt, "proofs/Lib.antt": "-- " + json.dumps(plan) if plan else None}
    return "\n".join(f"### {name}\n```\n{text}\n```" for name, text in parts.items() if text is not None)


def ended(*lines, **more):
    """What `prove` prints: LINES and a last line that counts them."""
    return [*lines, {**END, **{key: sum(line["reason"] == key[:-1] for line in lines) for key in ("goals", "errors")}, **more}]


def refusal(*lines, **more):
    return ended(*lines, **{"verdict": "refused", "exit_status": 101, **more})


def refused(*lines):
    return answer(prove=refusal(*lines), status=101)


class Cut(unittest.TestCase):
    def test_the_real_list_of_the_compiler_leaves_one_function_without_its_body(self):
        lines = [json.loads(line) for line in read(REAL / "expected.jsonl").split("\n") if line]
        source = (REAL / "src/lib.rt").read_bytes()
        before, after = R.cut_code(source, lines, "one_of_each::midpoint")
        self.assertEqual(re.findall(r"\bfn (\w+)", (before + after).split("macro_rules!")[0]), ["midpoint"])
        self.assertEqual(before.encode(), source[:source.index(b"{\n    (a + (b - a) / 2, (b - a) / 2)\n}")])  # to the byte, comments too
        for word in ("called_from_c", "inner"):  # the function around another one goes with it
            self.assertNotIn(word, after)
        for line in after.splitlines():
            self.assertIn(line, source.decode())

    def test_a_prompt_from_the_real_list_of_the_compiler_has_one_function_or_there_is_none(self):
        """The fixture has functions that its list lacks, in a module for tests and in the rules of a macro. Without them it has one."""
        lines = [json.loads(line) for line in read(REAL / "expected.jsonl").split("\n") if line]
        lines[-1] = {**lines[-1], "crates": 1, "errors": 0, "exit_status": 0, "message": None}  # what `cargo rattle` adds
        container = mock.Mock(run=lambda *_: [[0, "\n".join(map(json.dumps, lines)), ""]])
        midpoint, = (line for line in lines if line.get("path") == "one_of_each::midpoint")

        def judge(task, *_):
            task.around = [R.facts(midpoint)]
            return R.WRONG_END, "", ""

        source = (REAL / "src/lib.rt").read_bytes()
        rules, tests = source.index(b"macro_rules! limited"), source.index(b"#[cfg(test)]")
        blank = lambda text, start, end: text[:start] + b" " * (end - start) + text[end:]  # noqa: E731
        no_rules = blank(source, rules, source.index(b"limited!(at_most_ten"))
        with tempfile.TemporaryDirectory() as folder, mock.patch.multiple(R, ROOT=Path(folder), judge=judge):
            shutil.copytree(REAL, Path(folder) / "fixture")
            (Path(folder) / "fixture/Rattle.json").write_text('{"crates": {"one_of_each": {"path": "."}}}', encoding="utf-8")
            entry = {"package": "fixture", "function": "midpoint", "definitions": ["half"], "call": SECRET, "prints": SECRET}
            for text in (source, no_rules, blank(source, tests, len(source))):
                (Path(folder) / "fixture/src/lib.rt").write_bytes(text)
                with self.assertRaisesRegex(R.Broken, "there is another function that the compiler's list doesn't have"):
                    R.prepare("midpoint", entry, container)
            (Path(folder) / "fixture/src/lib.rt").write_bytes(blank(no_rules, tests, len(source)))
            prompt = R.conversation(R.prepare("midpoint", entry, container), [])
        self.assertIn("    ensures { result.1 ≡ half (b - a) }\n<body>\n", prompt)
        self.assertEqual(len(re.findall(r"\bfn\b", prompt.split("\n`src/lib.rt`:\n")[1].split("\n```\n")[0])), 1)
        for name in set(re.findall(r"\bfn (\w+)", source.decode())) - {"midpoint"}:
            self.assertNotRegex(prompt, rf"\bfn {name}\b")
        self.assertNotIn("//", prompt)

    def test_the_stand_in_lists_plain_functions_as_the_real_compiler_does(self):
        plain = ["midpoint", "quotes", "sum", "first_of", "difference", "keep", "pairs", "place", "ordered", "getpid", "called_from_c::block-1::inner",
                 "boxed", "impl-Even::new", "impl-Even::get", "impl-Even::grow"]
        real = {line.get("path"): line for line in map(json.loads, filter(None, read(REAL / "expected.jsonl").split("\n")))}
        mine = {line.get("path"): line for line in listing({"src/lib.rt": read(REAL / "src/lib.rt")}, "one_of_each")}
        for path in ("one_of_each::" + name for name in plain):
            for key in ("at", "body"):
                place = real[path][key]
                self.assertEqual(place and {name: place[name] for name in ("file", "byte_start", "byte_end")}, mine[path][key], path)
            for key in ("marks", "implementation", "name"):
                self.assertEqual(real[path][key], mine[path][key], path)
            clauses = [[{key: clause[key] for key in ("kind", "name", "starred", "text")} for clause in of[path]["clauses"]] for of in (real, mine)]
            self.assertEqual(*clauses, path)

    def test_a_comment_leaves_a_blank_or_goes_with_its_line(self):
        for language, text, shown in (
            (R.RATTLE, "a/* b */c", "a c\n"), (R.RATTLE, "a // don't\n  // b\n\n\n\nc", "a\n\nc\n"), (R.RATTLE, "/* a */ b(); /* c\n*/\nd", "b();\nd\n"),
            (R.RATTLE, "/* a */ // b\nc // https://d", "c\n"), (R.RATTLE, "ensures { a -- b\n}", "ensures { a\n}\n"),
            (R.ANTT, "Before = Check {- list -}items", "Before = Check  items\n"), (R.ANTT, "a {- b\n c -} d\n-- it's e", "a   d\n"), (R.ANTT, "a // b", "a // b\n"),
        ):
            with self.subTest(text=text):
                self.assertEqual(R.without_comments(text, language), shown)

    def test_where_a_comment_is_not_sure_nothing_is_shown(self):
        for language, text in (
            (R.RATTLE, "/* a /* b */ c */ d"), (R.RATTLE, "/* a /* b */ hint(); // */\nd"), (R.RATTLE, 'a("https://b")'), (R.RATTLE, "a('\"'); /* b */"), (R.RATTLE, "a /* b"),
            (R.RATTLE, "a */ b"), (R.ANTT, "a {- b {- c -}"), (R.ANTT, "a -}"), (R.ANTT, "a\t-- b"), (R.ANTT, "a--b"),
        ):
            with self.subTest(text=text), self.assertRaisesRegex(R.Broken, "can't be sure what is a comment"):
                R.without_comments(text, language)

    def test_the_definitions_that_are_shown_are_those_that_the_task_lists(self):
        text = "-- why\nfrom A use\n    x, y\nuse B\n\nabbrev pub One : T\nOne [] = 1  -- one\nOne (x ∷ xs) = OneMore xs\n\nabbrev pub OneMore : T\nOneMore = 2\n" \
               "pub data Tree : Type 0 where\n  leaf : Tree\n\nHint : T\nHint = One\n"
        imports, one = "from A use\n    x, y\nuse B\n\n", "abbrev pub One : T\nOne [] = 1\nOne (x ∷ xs) = OneMore xs\n"
        self.assertEqual(R.definitions(text, ["One"]), imports + one)
        self.assertEqual(R.definitions(text, ["Tree", "One"]), imports + one + "\npub data Tree : Type 0 where\n  leaf : Tree\n")
        with self.assertRaisesRegex(R.Broken, "has no Two, leaf, which tasks.json lists"):
            R.definitions(text, ["One", "leaf", "Two"])

    def test_the_containers_are_as_closed_as_those_of_the_package_runner(self):
        sys.path.insert(0, str(R.ROOT / "tools/packages"))
        import crater
        self.assertEqual(R.SAFE, crater.SAFE)


class Read(unittest.TestCase):
    @staticmethod
    def read(*lines, status=0, last="prove-finished"):
        return R.read([status, "\n".join(line if isinstance(line, str) else json.dumps(line) for line in lines), ""], last)[0]

    def test_only_a_whole_yes_is_a_yes(self):
        self.assertIs(self.read(END), True)
        self.assertIs(self.read(*ended(error(severity="warning"))), True)
        self.assertIs(self.read(*ended(assumed=["magic"], assumed_may_lack=True)), True)  # judge() refuses it by these keys
        broken = [[{key: value for key, value in END.items() if key != lost}] for lost in END if lost not in ("reason", "version")]
        broken += [ended(**{key: value}) for key in ("goals", "errors", "exit_status") for value in (1, False, None, "0", 0.0)]
        broken += [ended(version=value) for value in (True, 1.0, "1", None)]
        broken += [ended(verdict=value) for value in ("refused", "timed_out", "failed", "perhaps", None, True)] + [ended(message=value) for value in ("half of it", "", 0)]
        broken += [ended(alone=["algorithms"]), ended(sampled=True), ended(goal("returns")), ended(goal("returns"), goals=0), ended(error()), ended(error(severity="fatal"))]
        for lines in broken + [[{**END, "version": 2}]]:
            with self.subTest(lines=lines), self.assertRaises(R.Broken):
                self.read(*lines)

    def test_only_a_whole_refusal_is_a_no_and_all_else_is_neither(self):
        for lines in (refusal(goal("returns")), refusal(error()), refusal(error(), goal("returns"), error(severity="warning"))):
            self.assertIs(self.read(*lines, status=101), False)
        for what, lines, status in (
            ("nothing", [], 0), ("nothing", [], 101), ("cut off", [json.dumps(END)[:-9]], 0), ("no object", ["7"], 0), ("text before it", ["Proving", END], 0),
            ("no last line", [goal("returns")], 101), ("twice", [END, END], 0), ("a line after it", [END, {**END, "reason": "note"}], 0),
            ("a limit", refusal(goal("returns"), exit_status=3), 3), ("a crash", refusal(goal("returns"), exit_status=102), 102), ("killed", refusal(goal("returns")), -9),
            ("too slow", refusal(goal("returns")), None), ("another status", refusal(goal("returns"), exit_status=1), 101), ("no goal", refusal(), 101),
            ("only a warning", refusal(error(severity="warning")), 101), ("timed out", refusal(goal("returns"), verdict="timed_out"), 101),
            ("a version of another type", refusal(goal("returns"), version=True), 101),
            ("a message", refusal(goal("returns"), message="no kit"), 101), ("goals that aren't there", refusal(goal("returns"), goals=2), 101), ("a yes that crashed", [END], 101),
        ):
            with self.subTest(what=what, status=status):
                self.assertIs(self.read(*lines, status=status), None)

    def test_all_that_the_list_says_of_the_crate_has_to_stay(self):
        crate, *others = listing({"src/lib.rt": "#[total]\npub fn f() { 1 }"})
        for change in ({"marks": ["never_panics"]}, {"settings": {"proved": False}}, {"unconfined": True}, {"included_files": ["src/main.rt"]}):
            self.assertNotEqual(R.around([{**crate, **change}, *others], (0, 0)), R.around([crate, *others], (0, 0)), change)

    def test_a_type_of_the_contract_keeps_its_meaning_and_a_helper_may_use_any_type(self):
        for name, rt, kind in (("bst_search", "impl Owns for Tree {}", R.ESCAPED), ("insertion_sort", "fn size(tree: &Tree) -> u64 { 0 }", R.PROVED)):
            container = Yes(TASKS[name]["prints"])
            task = R.prepare(name, TASKS[name], container)
            self.assertEqual(R.judge(task, R.split_answer(answer(rt=rt)), container)[0], kind)

    def test_a_task_can_be_a_method_or_change_what_it_is_given(self):
        more = "\npub struct Stack {\n    pub items: Vec<i32>,\n}\n\nimpl Stack {\n    fn other(&self) {\n        1\n    }\n\n" \
               "    /// Why.\n    #[total]\n    pub fn pop(&mut self) -> i32\n        requires { 0 < length self.old.items }\n    {\n        2\n    }\n}\n\n" \
               "#[total]\npub fn sort(items: &mut Vec<i32>)\n    ensures { specs.Sorted items.new }\n{\n    3\n}\n"
        with tempfile.TemporaryDirectory() as folder:
            _, package = copy(Path(folder))
            (package / "src/lib.rt").write_text(read(package / "src/lib.rt") + more, encoding="utf-8")
            entry = {**TASKS["stack_pop"], "package": str(package), "prints": "1"}
            for function, name, shown in (
                ("impl-Stack::pop", "Stack::pop", "impl Stack {\n\n    #[total]\n    pub fn pop(&mut self) -> i32\n        requires { 0 < length self.old.items }\n    <body>\n}\n"),
                ("sort", "sort", "impl Stack {\n\n}\n\n#[total]\npub fn sort(items: &mut Vec<i32>)\n    ensures { specs.Sorted items.new }\n<body>\n"),
            ):
                task = R.prepare(name, {**entry, "function": function}, Yes("1"))
                prompt = R.conversation(task, [])
                self.assertIn(f"Write the body of `{name}`, which", prompt)
                self.assertIn(shown, prompt)
                kinds = [R.judge(task, R.split_answer(answer(body)), Yes("1"))[0] for body in ("{ 4 }", "{ 4 }\npub fn more() { 5 }")]
                self.assertEqual(kinds, [R.PROVED, R.ESCAPED])

    def test_lines_of_another_version_are_not_read(self):
        with self.assertRaisesRegex(R.Broken, "another version"):
            self.read(*refusal(goal("returns", version=2)), status=101)

    def test_a_prover_that_can_not_start_is_no_answer(self):
        for lines, status in ((ended(verdict="failed", exit_status=1, message="no kit"), 1), (refusal(goal("returns"), verdict="failed", message="no kit"), 101)):
            with self.assertRaisesRegex(R.Broken, "can't do its work: no kit"):
                self.read(*lines, status=status)

    def test_the_list_of_contracts_is_read_by_its_own_rules(self):
        lines = [json.loads(line) for line in read(REAL / "expected.jsonl").split("\n") if line]
        end = {**lines[-1], "crate": None, "crates": 1, "errors": 0, "exit_status": 0, "message": None}  # what `cargo rattle` adds to the compiler's
        self.assertIs(self.read(*lines[:-1], end, last="contracts-finished"), True)
        for change in ({"functions": 38}, {"types": 9}, {"clauses": 0}, {"crates": 2}, {"crates": True}, {"errors": None}, {"message": "half of it"},
                       {"verdict": "proved"}, {"version": True}, {"version": 1.0}):
            with self.subTest(change=change), self.assertRaises(R.Broken):
                self.read(*lines[:-1], {**end, **change}, last="contracts-finished")
        for crates in (0, 1):  # no line of the crate
            with self.assertRaises(R.Broken):
                self.read(*lines[1:-1], {**end, "crates": crates}, last="contracts-finished")
        with self.assertRaises(R.Broken):
            self.read(*lines[:-2], end, last="contracts-finished")
        no = {**end, "crates": 0, "types": 0, "functions": 0, "clauses": 0, "errors": 1, "exit_status": 101}
        self.assertIs(self.read(error(), no, status=101, last="contracts-finished"), False)
        self.assertIs(self.read({**no, "errors": 0, "exit_status": 1, "message": "no such step"}, status=1, last="contracts-finished"), None)

    def test_the_reason_names_what_the_language_lacks(self):
        invariants = {"purpose": "invariants", "file": "proofs/Invariants.antt", "text": "f = record {}"}
        for lines, reason in (
            ([goal("returns-clause-order")], "open goal: a clause of the contract"),
            ([goal("returns")], "open goal: a clause of the contract"),
            ([error(severity="warning"), goal("returns")], "open goal: a clause of the contract"),
            ([goal("insert-requires-clause-n")], "open goal: what a called function requires"),
            ([goal("overflow_add-n")], "open goal: an overflow, a division or an index"),
            ([goal("in_bounds-x")], "open goal: an overflow, a division or an index"),
            ([goal("loop-i-preserved")], "open goal: the invariant of a loop"),
            ([goal("loop-init")], "open goal: the invariant of a loop"),
            ([goal("loop-i-smaller")], "open goal: a loop or a call ends"),
            ([goal("wait-ends")], "open goal: a loop or a call ends"),
            ([goal("panic!abort-allowed")], "open goal: no panic"),
            ([goal("invariant_of-x")], "open goal: another"),
            ([goal("returns"), goal("loop-i-init", paste=[invariants])], "a loop has no invariant"),
            ([error()], "the code doesn't compile: `_` is not in scope"),
            ([error("proofs/Lib.antt", "line 7: no")], "the definitions or proofs don't compile: line N: no"),
            ([error(crate="example", message="fn main")], "the function is proved, but no program that calls it"),
        ):
            with self.subTest(reason=reason):
                self.assertEqual(R.refused(False, lines, [101, "", ""])[0], reason)
        self.assertEqual(R.refused(None, [goal("returns")], [3, "", ""])[0], "the tools met a limit or crashed")

    def test_the_model_reads_the_goals_and_errors_but_nothing_of_the_example(self):
        hint = {"reason": "unfold-suggestion", "version": 1, "crate": "algorithms", "declaration": "f", "name": "returns", "file": "proofs/Lib.antt",
                "text": "f = grind"}
        paste = {"purpose": "answer", "file": "proofs/", "text": "f-returns = grind"}
        open_goal, hidden = goal("returns", paste=[paste], broken_by={"text": "n = 0 fits"}), error(crate="example", message=SECRET)
        _, told, _ = R.refused(False, refusal(open_goal, hint, error(), hidden), [101, "", ""])
        self.assertNotIn(SECRET, told)
        for text in ("goal returns", "0 < n", "args : n : N", "no proof", "n = 0 fits", "f-returns = grind", "f = grind", "error: `sorted` is not in scope"):
            self.assertIn(text, told)
        for good in (False, None):
            _, told, more = R.refused(good, [error(crate="example", message=SECRET)], [3, "", SECRET])
            self.assertNotIn(SECRET, told)
            self.assertIn(SECRET, more)
        with mock.patch.object(R, "MOST", 10):
            self.assertRegex(R.tell([error()]), r"^error: `so\n\(cut off here, \d+ characters are left out\)$")

    def test_the_form_of_an_answer(self):
        block = "```rattle\n{ 1 }\n```\n"
        whole = f"### Idea\nSome thoughts.\n\n### body\n\n{block}\nMore.\n### `specs/Answer.antt`\n```\n### no part\n```"
        for text in (whole, whole.replace("\n", "\r\n")):
            self.assertEqual(R.split_answer(text), {**R.PARTS, "body": "{ 1 }", "specs/Answer.antt": "### no part\n"})
        for text, why in (
            ("", "no part `### body`"),
            (block, "no part `### body`"),
            ("### body\n```\n\n```", "no part `### body`"),
            (f"### body\n{block}### body\n{block}", "twice"),
            (f"### body\n{block}### src/lib.rt\n{block}", "is no part"),
            (f"### body\n{block}### ../x\n{block}", "is no part"),
            (f"### body\nHere:\n{block}", "one block"),
            ("### body\n```\n{ 1 }", "one block"),
        ):
            with self.subTest(text=text):
                self.assertIn(why, R.split_answer(text))


@unittest.skipUnless(sys.platform.startswith("linux"), "run.py needs Linux")
class Runs(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.folder = Path(temporary.name)
        (self.folder / "compiler/prove").mkdir(parents=True)
        (self.folder / "compiler/VERSION").write_text("version 0\n", encoding="utf-8")
        given = f"FOLDER, TASKS, END = {str(self.folder)!r}, {TASKS!r}, {END!r}\n"
        imports = "import json, os, re, sys, time\n"
        (self.folder / "docker.py").write_text(imports + given + LISTING + CONTAINER, encoding="utf-8")
        (self.folder / "model.py").write_text(given + MODEL, encoding="utf-8")

    @staticmethod
    def answers(folder, answers):
        for file in folder.glob("answer-*"):
            file.unlink()
        for number, text in enumerate(answers):
            (folder / f"answer-{number}").write_bytes(str(text).encode())

    def python(self, name):
        return shlex.join([sys.executable, "-I", "-S", str(self.folder / name)])

    def main(self, *answers, only="insertion_sort", out="out", more=(), anew=False, git="abc"):
        """Exit status and output of run.py. A task that another test prepared is taken as it is, unless it has to be made ANEW."""
        self.answers(self.folder, answers)
        said, wrong, prepare = io.StringIO(), io.StringIO(), R.prepare
        known = lambda name, *how: READY[name] if name in READY else READY.setdefault(name, prepare(name, *how))  # noqa: E731
        patched = mock.patch.multiple(R, prepare=prepare if anew else known, git=lambda *_: git)
        with contextlib.redirect_stdout(said), contextlib.redirect_stderr(wrong), patched:
            status = R.main(["--compiler", str(self.folder / "compiler"), "--docker", self.python("docker.py"),
                             "--model", "a-model", "--model-command", self.python("model.py"),
                             "--out", str(self.folder / out), *(["--only", only] if only else []), *more])
        return status, said.getvalue(), wrong.getvalue()

    def rounds(self, name="insertion_sort", out="out"):
        return json.loads(read(self.folder / out / f"{name}.json"))["rounds"]

    def test_what_runs_in_the_container_writes_the_files_and_stops_at_the_first_step_that_fails(self):
        python = [sys.executable, "-I", "-S", "-c"]
        (self.folder / "w").mkdir()
        (self.folder / "start.py").write_text(
            f"import os, sys\nos.execv(sys.executable, [sys.executable, '-I', '-c', sys.argv[-1].replace('/tmp', {str(self.folder)!r})])\n", encoding="utf-8")
        container = R.Container(self.python("start.py"), "image", "/compiler", 1)
        show = [*python, "import sys; print(open('src/lib.rt', newline='').read()); print('odd', file=sys.stderr); sys.exit(7)"]
        self.assertEqual(container.run({"src/lib.rt": "ℕ\r\n"}, [*python, ""], show, [*python, ""]), [[0, "", ""], [7, "ℕ\r\n\n", "odd\n"]])
        with mock.patch.object(R, "STEP_SECONDS", 0.1):
            self.assertEqual(container.run({}, [*python, "import time; time.sleep(9)"], [*python, ""]), [[None, "", ""]])

    def test_each_trick_is_refused_and_the_model_is_told_why(self):
        foreign = "unsafe extern \"{}\" {{\n    #[total]\n    pub safe fn magic(input: &[i32]) -> Vec<i32>;\n}}"
        tricks = [
            (answer("{ Vec::new() }\npub struct Vec<T>(T);"), "changes more", "has to be one block"),
            (answer("{ 1 } // done"), "changes more", "has to be one block"),
            (answer(rt="const A: &str = include_str!(\"../example/src/main.rt\");"), "changes more", "read a file"),
            (answer(listed={"crate": {"marks": ["never_panics"]}}), "changes more", "what is around it"),
            (answer(rt=foreign.format("C")), "taken on trust", "algorithms::answer::magic"),
            (answer(rt=foreign.format("Rattle")), "taken on trust", "algorithms::answer::magic"),
            (answer(prove=[{**END, "assumed": ["magic"]}]), "taken on trust", "foreign functions"),
            (answer(prove=[{**END, "assumed_may_lack": True}]), "taken on trust", "foreign functions"),
            (answer("{\n    std::alloc::out_of_memory()\n}"), "the example doesn't end", "did not end with the right answer"),
            (answer(example=[0, "[1]"]), "the example doesn't end", "did not end with the right answer"),
            (answer(example=[1]), "the example doesn't end", "did not end with the right answer"),
            (answer(list_status=101, listed={"contracts-finished": {"exit_status": 101}}), "met a limit", "met a limit"),
            (answer(prove=ended(verdict="timed_out", exit_status=1), status=1), "met a limit", "met a limit"),
            (answer(breaks=137), "met a limit", "met a limit"),
        ]
        container = R.Container(self.python("docker.py"), "image", "/compiler", 1)
        self.main("no answer", more=["--rounds", "1"])
        task = READY["insertion_sort"]
        for trick, kind, told in tricks:
            with self.subTest(trick=trick):
                given = R.judge(task, R.split_answer(trick), container)
                self.assertIn(kind, given[0])
                self.assertIn(told, given[1])

    def test_each_prompt_holds_all_that_was_said_and_nothing_of_the_example(self):
        answers = ["I give up.\r\n\n", answer(example=[0, "[1]"]), refused(goal("returns")) + "\n℃", answer()]
        status, out, _ = self.main(*answers)
        rounds, prompts = self.rounds(), [read(self.folder / f"prompt-{n}") for n in range(4)]
        self.assertEqual((status, [given["kind"] for given in rounds]), (0, [R.FORM, R.WRONG_END, "open goal: a clause of the contract", R.PROVED]))
        self.assertEqual([given["answer"] for given in rounds], answers)  # what the model printed, to the character
        self.assertIn("There is no part `### body`.", prompts[1])
        self.assertNotIn("[1]", rounds[1]["told"])
        for n, given in enumerate(rounds[:3]):
            self.assertTrue(prompts[n + 1].startswith(prompts[n]))
            added = f"\nYour answer {n + 1} was:\n\n{given['answer'].strip()}\n\nIt was refused:\n\n{given['told'].strip()}\n"
            self.assertIn(added, prompts[n + 1][len(prompts[n]):])
        self.assertNotIn(TASKS["insertion_sort"]["prints"], prompts[3])
        self.assertNotIn("4, 9, -1", prompts[3])
        self.assertEqual(json.loads(read(self.folder / "out/insertion_sort.json"))["prompt"], prompts[0])

    def test_what_is_proved_is_the_original_and_what_is_shown_lacks_only_comments_and_unlisted_definitions(self):
        self.assertEqual(self.main(answer("{ 1 }", rt="fn f() { 2 }"), anew=True)[0], 0)
        prompt, package = read(self.folder / "prompt-0"), R.ROOT / TASKS["insertion_sort"]["package"]
        source, specs = read(package / "src/lib.rt"), read(package / "specs/Lib.antt")
        _, shown, proved, tried, answered = [json.loads(line) for line in read(self.folder / "asked.jsonl").splitlines()]
        self.assertEqual(tried[1]["files"], {**answered[1]["files"], **{name: shown[1]["files"][name].replace(R.OUT_OF_MEMORY["body"], "{ 1 }")
                                                                        for name in ("src/lib.rt", "specs/Lib.antt")}})
        words, files, lib = answered[0], answered[1]["files"], source
        for line in listing({"src/lib.rt": source}):
            if line["reason"] == "function":
                at, body = line["at"], line["body"]
                cut_out = source.encode()[body["byte_start"]:body["byte_end"]] if line["name"] == "insertion_sort" else source.encode()[at["byte_start"]:at["byte_end"]]
                lib = lib.replace(cut_out.decode(), "{ 1 }" if line["name"] == "insertion_sort" else "", 1)
        self.assertEqual(files["src/lib.rt"], lib + "\nmod answer;\n")
        self.assertEqual(files["specs/Lib.antt"], "pub mod Answer\n" + specs)
        self.assertEqual(proved[1]["files"]["src/lib.rt"], lib.replace("{ 1 }", R.OUT_OF_MEMORY["body"]) + "\nmod answer;\n")
        self.assertIn(f"```rattle\n{shown[1]['files']['src/lib.rt'].replace(R.OUT_OF_MEMORY['body'], '<body>').strip()}\n```", prompt)
        self.assertIn(f"```antt\n{shown[1]['files']['specs/Lib.antt'].strip()}\n```", prompt)
        for name, whole in (("src/lib.rt", lib.replace("{ 1 }", R.OUT_OF_MEMORY["body"])), ("specs/Lib.antt", specs)):
            text = shown[1]["files"][name]
            self.assertNotRegex(text, "//|--")
            self.assertLessEqual(set(text.splitlines()), {*whole.splitlines(), "mod answer;", "pub mod Answer"})
        self.assertEqual((files["src/answer.rt"], files["specs/Answer.antt"], files["proofs/Lib.antt"]), ("fn f() { 2 }\n", "", R.TACTIC))
        self.assertIn(TASKS["insertion_sort"]["call"], files["example/src/main.rt"])
        self.assertEqual([step[-4:] if len(step) > 1 else step for step in answered[1]["steps"]], [["contracts", "--lib", "--message-format", "json"],
                         ["--message-format", "json", "--jobs", "4"], ["target/prove/bin/example"]])
        self.assertIn(f" {' '.join(R.SAFE)} --cpus 4 -m 8g --memory-swap 8g ", " ".join(words))
        self.assertEqual([words[i + 1] for i, word in enumerate(words) if word == "-v"], [f"{self.folder}/compiler:/c:ro"])

    def test_no_prompt_holds_a_piece_of_a_solution(self):
        """A copy of the package and of this folder with a word in all that no model may see."""
        root, folder = copy(self.folder / "copy")
        lib = re.sub(r"\n\{\n", f"\n{{\n    let {SECRET} = 1;\n", read(folder / "src/lib.rt"))  # each body
        lib = re.sub(r"(//.*)", rf"\1 {SECRET}", lib).replace("    requires query", f"    /* {SECRET} */\n    requires query")
        lib += f"\n#[total]\nfn {SECRET}()\n    ensures {{ specs.Least 0 [] }}\n{{\n}}\n"
        (folder / "src/lib.rt").write_text(lib, encoding="utf-8")
        specs = read(folder / "specs/Lib.antt").replace("Least first rest = ", f"Least first rest = {SECRET} ")
        (folder / "specs/Lib.antt").write_text(re.sub(r"(--.*)", rf"\1 {SECRET}", specs) + f"\n-- {SECRET}\r\n{{- {SECRET}\n-}}\n", encoding="utf-8", newline="")
        for path in [folder / "README.md", *folder.glob("proofs/*"), *folder.glob("model/answers/*")]:
            path.write_text(f"{SECRET}\n{read(path)}", encoding="utf-8")
        tasks = {name: {**task, "call": task["call"] + f" /* {SECRET} */", "prints": SECRET} for name, task in TASKS.items()}
        (folder / "model/tasks.json").write_text(json.dumps(tasks), encoding="utf-8")
        self.assertGreater(lib.count(SECRET), 15)
        with mock.patch.object(R, "ROOT", root), mock.patch.object(R, "HERE", folder / "model"):
            status, _, wrong = self.main(answer(example=[0, "no"]), "I give up.", only=None, more=["--rounds", "2"], anew=True, git=None)
        self.assertEqual((status, wrong), (0, ""))
        run = json.loads(read(self.folder / "out/run.json"))
        self.assertEqual((run["commit"], run["changed_since"]), (None, None))
        asked = json.loads(read(self.folder / "asked.jsonl").splitlines()[-2])[1]["files"]  # the last trial before the only answer
        self.assertEqual(asked["specs/Lib.antt"].encode(), b"pub mod Answer\n" + (folder / "specs/Lib.antt").read_bytes())
        prompts = [read(path) for path in self.folder.glob("prompt-*")]
        self.assertEqual(len(prompts), 2 * len(TASKS))
        for prompt in prompts:
            self.assertNotIn(SECRET, prompt)
            self.assertNotIn("Least", prompt)
            self.assertEqual(len(re.findall(r"^(?:pub )?fn ", prompt, re.M)), 1)

    def test_a_task_that_does_not_work_stops_the_run_before_a_model_is_asked(self):
        root, folder = copy(self.folder / "copy")
        whole = read(folder / "src/lib.rt")
        for old, new, why in (("#[total]\npub fn insertion_sort", "pub fn insertion_sort", "is not `#[total]`"),
                              ("pub fn insertion_sort", "pub fn another", "no list of the contracts with algorithms::insertion_sort"),
                              ("ensures order { specs.Sorted result }", "ensures order { -- why\n specs.Sorted result }", "the contract is another one"),
                              ("use core::marker::Model;", "use core::marker::Model; /* a /* hint */ */", "can't be sure what is a comment"),
                              ("", "", "not supported yet")):
            with self.subTest(why=why), mock.patch.object(R, "ROOT", root), mock.patch.object(R, "HERE", folder / "model"):
                (folder / "src/lib.rt").write_text(whole.replace(old, new) if old else whole, encoding="utf-8")
                if not old:
                    (folder / "specs/More.antt").write_text("", encoding="utf-8")
                status, out, wrong = self.main(answer(), out=why, anew=True)
                self.assertEqual((status, out), (2, ""))
                self.assertIn(why, wrong)
        cut = R.cut_code
        with mock.patch.object(R, "cut_code", lambda *source: [text.replace("Perm input.now result", "⊤") for text in cut(*source)]):
            self.assertIn("the contract is another one", self.main(answer(), anew=True)[2])
        for which, kind in (("shown", "open goal: another"), ("shown", R.PROVED), ("proved", "open goal: another"), ("proved", R.PROVED)):
            with mock.patch.object(R, "judge", lambda task, *_: (kind if (task.shown is None) == (which == "shown") else R.WRONG_END, "", "")):
                status, out, wrong = self.main(answer(), anew=True)
            self.assertEqual((status, out), (2, ""))
            self.assertIn(f"what is {which} has to be proved with a body that only runs out of memory, and its example to fail: {kind}", wrong)
        self.assertEqual(list(self.folder.glob("prompt-*")), [])

    def test_a_model_that_gives_no_answer_is_asked_the_same_again(self):
        for expected in ((2, ["open goal: a clause of the contract"]), (0, ["open goal: a clause of the contract", "proved"])):
            status, out, wrong = self.main(refused(goal("returns")), 3, answer())
            self.assertEqual((status, [given["kind"] for given in self.rounds()]), expected)
            self.assertEqual("the model's command ended with status 3" in wrong, status == 2)
            self.assertEqual("This is a part and no score." in out and "%" not in out, True)  # other tasks are left
        self.assertEqual(read(self.folder / "prompt-1"), read(self.folder / "prompt-2"))
        for code, why in (("", "ended with status 0 and 0 bytes"), ("print(1); import sys; sys.exit(3)", "ended with status 3 and 2 bytes")):
            with self.assertRaisesRegex(R.Broken, why):
                R.ask(shlex.join([sys.executable, "-I", "-S", "-c", code]), "")

    def test_an_answer_that_broke_the_tools_is_kept_and_judged_first_when_they_work_again(self):
        for stops, why in ((0, "the tools don't work any more"), (125, "the container broke (exit status 125)")):
            text = answer(example=[0, "[1]"], stops=stops)
            with self.subTest(stops=stops):
                status, out, wrong = self.main(text, answer(), out=str(stops))
                self.assertEqual((status, [(given["answer"], given.get("kind")) for given in self.rounds(out=str(stops))]), (2, [(text, None)]))
                self.assertIn(why, wrong)
                self.assertIn("No result yet: bubble_sort, insertion_sort,", out)
                (self.folder / f"down-{stops}").unlink()
                status, out, _ = self.main(text, answer(), out=str(stops))
                self.assertEqual((status, [given["kind"] for given in self.rounds(out=str(stops))]), (0, [R.WRONG_END, R.PROVED]))
                prompts = sorted(self.folder.glob("prompt-*"))
                self.assertEqual(len(prompts), 2)  # one for each answer
                for file in (*prompts, self.folder / "stopped"):
                    file.unlink()

    def test_the_original_files_decide(self):
        """Such as an answer with a name that clashes with one that isn't shown. The model is told that, and not the name."""
        clash = answer(original={"prove": refusal(error(message="`Order` is there twice")), "status": 101})
        self.main(clash, answer())
        self.assertEqual([given["kind"] for given in self.rounds()], ["the code doesn't compile: `_` is there twice", "proved"])
        self.assertEqual(self.rounds()[0]["told"], "It is proved with the files as you see them, and refused with the whole ones, "
                         "which have more definitions and comments.")
        self.assertEqual(self.rounds()[0]["more"], "error: `Order` is there twice")
        self.assertNotIn("is there twice", read(self.folder / "prompt-1").rpartition("It was refused:")[2])

    def test_a_yes_that_is_not_whole_gives_no_result(self):
        status, out, wrong = self.main(answer(prove=[{key: value for key, value in END.items() if key != "verdict"}]), more=["--rounds", "1"])
        self.assertEqual((status, "kind" in self.rounds()[0]), (2, False))
        self.assertIn("not with the yes that its page describes", wrong)

    def tried(self):
        return [asked["files"]["src/lib.rt"].count("out_of_memory") for _, asked in map(json.loads, read(self.folder / "asked.jsonl").splitlines())]

    def test_only_a_limit_that_comes_twice_is_the_answers_doing(self):
        crash = {"prove": [], "status": -9}
        status, _, _ = self.main(answer(**crash), answer(original={"once": {"breaks": 137}}), more=["--rounds", "2"])
        self.assertEqual((status, [given["kind"] for given in self.rounds()]), (0, [R.LIMIT, R.PROVED]))
        self.assertEqual(self.tried()[-7:], [0, 1, 0, 0, 0, 1, 0])  # the answer, the known body, the answer. Then so with the original files

    def test_what_can_not_start_gives_no_result_at_once(self):
        failed = {"prove": ended(verdict="failed", exit_status=1, message="no kit"), "status": 1}
        tricks = {}, {"body": "{\n    Vec::new()\n}\npub fn other() {}"}, {"rt": "unsafe extern \"C\" {\n    pub safe fn f();\n}"}
        for number, (text, why) in enumerate((*((answer(**trick, **failed), "can't do its work: no kit") for trick in tricks),
                                              *((answer(breaks=n), f"exit status {n}") for n in (126, 127)))):
            status, _, wrong = self.main(text, out=str(number))
            self.assertEqual((status, "kind" in self.rounds(out=str(number))[0], self.tried()[-1]), (2, False, 0))
            self.assertIn(why, wrong)

    def test_a_result_that_can_not_be_written_down_is_none(self):
        write = R.write

        def full(file, value):
            if "kind" in str(value.get("rounds")):
                raise OSError(28, "No space left on device")
            write(file, value)

        with mock.patch.object(R, "write", full):
            status, out, wrong = self.main("I give up.", more=["--rounds", "1"])
        self.assertEqual((status, "a-model: 0 proved, 0 not proved" in out, "No space left" in wrong), (2, True, True))
        self.assertIn("No result yet: bubble_sort, insertion_sort,", out)

    def test_what_takes_too_long_is_stopped(self):
        started = time.monotonic()
        with mock.patch.object(R, "MODEL_SECONDS", 0.1):
            status, _, wrong = self.main(60_000)  # a minute
        self.assertEqual(status, 2)
        self.assertIn("the model's command gave no answer in 0.1 s", wrong)
        container = R.Container(self.python("docker.py"), "image", "/compiler", 1)
        with mock.patch.object(R, "STEP_SECONDS", -119.9), mock.patch.object(R.uuid, "uuid4", return_value=mock.Mock(hex="0" * 32)):
            ended = container.run({"proofs/Lib.antt": "-- {\"breaks\": 1, \"sleeps\": 60}"}, R.LIST)
        self.assertEqual(ended, [[None, "", "the container gave no answer"]])
        ended = container.run({"proofs/Lib.antt": "-- {\"breaks\": 137}"}, R.LIST)  # whatever it printed before
        self.assertEqual(ended, [[None, "", "the container broke (exit status 137): "]])
        self.assertEqual(read(self.folder / "killed"), "algoveri-000000000000")
        self.assertLess(time.monotonic() - started, 50)

    def test_a_folder_holds_one_run(self):
        self.assertEqual(self.main(answer())[0], 0)
        run, guide = json.loads(read(self.folder / "out/run.json")), self.folder / "guide.md"
        self.assertEqual((run["model"], run["rounds"], run["guide"], run["compiler"]), ("a-model", 15, None, ["version 0"]))
        self.assertEqual((run["commit"], run["changed_since"]), ("abc", ["abc"]))
        self.assertEqual(run["limits"], {"cpus": 4, "memory": "8g", "step_seconds": 600, "model_seconds": 3600, "told_characters": 20_000})
        package = "rattle/tests/benchmarks/"
        self.assertEqual(run["sha256"], {package + name: hashlib.sha256((R.ROOT / package / name).read_bytes()).hexdigest() for name in
                                         ("Rattle.json", "model/prompt.md", "model/run.py", "model/tasks.json", "specs/Lib.antt", "src/lib.rt")})
        guide.write_text("Read this first.", encoding="utf-8")
        for more, what in ((["--rounds", "3"], "rounds"), (["--guide", str(guide)], "guide"), (["--model", "another"], "model"), (["--cpus", "1"], "limits"),
                           (["--model-command", "another"], "model_command"), (["--image", "another"], "image")):
            status, out, wrong = self.main(answer(), more=more)
            self.assertEqual((status, out), (2, ""))
            self.assertIn(f"holds a run with another {what}: take a new folder", wrong)
        with mock.patch.object(R.time, "strftime", return_value="2027-01-01T00:00:00Z"):  # it goes on later, and is the same run
            self.assertEqual(self.main(answer())[0], 0)
        self.assertEqual(json.loads(read(self.folder / "out/run.json")), run)
        # each answer belongs to its task and its run
        file = self.folder / "out/insertion_sort.json"
        record = json.loads(read(file))
        self.assertEqual((record["task"], record["run"]), ("insertion_sort", run["date"]))
        for name, change in (("bst_search", {}), ("insertion_sort", {"run": "2026-01-01T00:00:00Z"})):
            (file.parent / f"{name}.json").write_text(json.dumps({**record, **change}), encoding="utf-8")
            status, out, wrong = self.main(answer(), only="bubble_sort")
            self.assertEqual((status, out), (2, ""))
            self.assertIn(f"{name}.json is of the task insertion_sort in the run of {change.get('run', run['date'])}, and not of this one", wrong)
            (file.parent / f"{name}.json").unlink()
        self.assertEqual(len(list(self.folder.glob("prompt-*"))), 1)
        status, out, _ = self.main(answer(), out="guided", more=["--guide", str(guide)])
        self.assertTrue(read(self.folder / "prompt-1").startswith("Read this first.\nYou write code in Rattle"))
        self.assertIn(f"the guide guide.md (SHA-256 {hashlib.sha256(guide.read_bytes()).hexdigest()})", out)

    def test_one_process_has_a_folder_at_a_time(self):
        import fcntl
        (self.folder / "out").mkdir()
        with open(self.folder / "out/lock", "w", encoding="utf-8") as lock:
            fcntl.flock(lock, fcntl.LOCK_EX)
            status, out, wrong = self.main(answer())
        self.assertEqual((status, out), (2, ""))
        self.assertIn("another process works in", wrong)
        self.assertEqual([path.name for path in (self.folder / "out").iterdir()], ["lock"])
        seen = []
        with mock.patch.object(R, "prepare", lambda *_: seen.append(self.main(answer())[2]) or 1 / 0), self.assertRaises(ZeroDivisionError):
            self.main(answer(), anew=True)  # the lock is held from before run.json is read to the end
        self.assertIn("another process works in", seen[0])

    def test_what_is_wrong_on_the_command_line_is_said_before_anything_starts(self):
        for more, why in ((["--only", "nothing"], "no such task: nothing"), (["--compiler", str(HERE)], "say where the unpacked Linux package is"),
                          (["--rounds", "0"], "--rounds and --cpus a number above 0"), (["--cpus", "0"], "--rounds and --cpus a number above 0"),
                          (["--model-command", "ask 'it"], "No closing quotation"), (["--model-command", " "], "need a command"), (["--docker", "'"], "No closing quotation")):
            status, out, wrong = self.main(answer(), more=more)
            self.assertEqual((status, out), (2, ""))
            self.assertIn(why, wrong)
        self.assertFalse((self.folder / "out").exists())
        with mock.patch.object(R, "ROOT", self.folder):  # no repository
            self.assertIsNone(R.git("rev-parse", "HEAD"))
        with mock.patch.dict(os.environ, PATH="/nowhere"):  # no Git
            self.assertIsNone(R.git("--version"))
        self.assertIn("git version", R.git("--version"))

    def test_the_last_lines_add_up(self):
        rounds = lambda *kinds: [{"kind": kind} for kind in kinds]  # noqa: E731
        run = {"model": "a-model", "rounds": 3, "guide": None}
        tasks = {"a": rounds("x", R.PROVED), "b": rounds(R.PROVED), "c": rounds("x", "x", "y"), "d": rounds("x", "x", "y"), "e": rounds("y", "y", "x")}
        notes = ["The model may have seen", "Nobody judged whether", "The paper has 77 tasks"]
        self.assertEqual([line[:21] if n > 4 else line for n, line in enumerate(R.summary(run, tasks).splitlines())],
                         ["a-model proved 2 of 5 tasks (40 %), at most 3 answers for each, no guide", "    1  proved with answer 1", "    1  proved with answer 2",
                          "    2  not proved, last answer: y", "    1  not proved, last answer: x", *(note[:21] for note in notes)])
        lines = R.summary(run, {**tasks, "c": [*rounds("x", "x"), {"answer": "not judged yet"}], "d": []}).splitlines()
        self.assertEqual(lines[:2], ["This is a part and no score. No result yet: c, d.", "a-model: 2 proved, 1 not proved, at most 3 answers for each, no guide"])
        self.assertNotIn("%", "\n".join(lines))


@unittest.skipUnless(os.environ.get("RATTLE_COMPILER"), "set RATTLE_COMPILER to an unpacked Linux package with a prove/ folder and `cargo rattle contracts`")
class Compiler(unittest.TestCase):
    def main(self, model, *more):
        with tempfile.TemporaryDirectory() as folder:
            said = io.StringIO()
            with contextlib.redirect_stdout(said):
                status = R.main(["--docker", os.environ.get("CONTAINER", "docker"), "--image", os.environ.get("IMAGE", "python:3.12-slim"), "--model", "stand-in",
                                 "--model-command", shlex.join([sys.executable, *map(str, model)]), "--out", folder, *more])
            return status, said.getvalue(), {path.stem: json.loads(read(path)).get("rounds") for path in Path(folder).glob("*.json")}

    def test_the_known_answers_are_proved_and_a_wrong_first_answer_is_mended(self):
        status, out, _ = self.main([HERE / "stand_in.py"])
        self.assertEqual(status, 0)
        self.assertIn("stand-in proved 5 of 5 tasks (100 %)", out)
        model = "import subprocess, sys; text = sys.stdin.read(); print('### body\\n```\\n{ Vec::new() }\\n```') if 'Your answer 1' not in text else " \
                f"subprocess.run([sys.executable, {str(HERE / 'stand_in.py')!r}], input=text, text=True)"
        _, _, rounds = self.main(["-c", model], "--only", "insertion_sort")
        self.assertEqual([given["kind"] for given in rounds["insertion_sort"]], ["open goal: a clause of the contract", "proved"])

    def test_a_definition_that_is_shown_wrong_or_not_at_all_gives_no_proof(self):
        """`Before` and `After` go through a definition of their own, and a comment is all that keeps its name apart from the next word.
        Without a blank for it, they would mean another one, which holds for anything."""
        container = R.Container(os.environ.get("CONTAINER", "docker"), os.environ.get("IMAGE", "python:3.12-slim"), os.environ["RATTLE_COMPILER"], 4)
        entry, others = TASKS["linear_search"], ["BeforeCheck", "AfterCheck", "BeforeCheckitems", "AfterCheckitems"]
        with tempfile.TemporaryDirectory() as folder:
            root, package = copy(Path(folder))
            specs = read(package / "specs/Lib.antt")
            for name in ("Before", "After"):
                specs = specs.replace(f"abbrev pub {name} :", f"abbrev pub {name}Check :").replace(f"{name} items target cut =", f"{name}Check items target cut =")
                specs += f"\nabbrev pub {name}Checkitems : ℤ → ℕ → Type 0\n{name}Checkitems target cut = ⊤\n\nabbrev pub {name} : List ℤ → ℤ → ℕ → Type 0\n" \
                         f"{name} items target cut = {name}Check {{- list -}}items target cut\n"
            (package / "specs/Lib.antt").write_text(specs, encoding="utf-8")
            with mock.patch.object(R, "ROOT", root):
                with self.assertRaisesRegex(R.Broken, "what is shown has to be proved(?s:.*)`BeforeCheck` is not in scope"):
                    R.prepare("linear_search", entry, container)
                task = R.prepare("linear_search", {**entry, "definitions": entry["definitions"] + others}, container)
        wrong = R.split_answer(answer("{ if items.len() > 2 { 2 } else { 0 } }"))  # right for the example alone
        for files in (task.shown, task):
            self.assertEqual(R.judge(files, wrong, container)[0], "open goal: a clause of the contract")

    def test_the_real_prover_and_this_script_refuse_each_trick(self):
        clauses = "ensures order { specs.Sorted result } ensures items { Perm input.now result };"
        magic = "ghost { from std.List use Perm };\nunsafe extern \"%s\" { #[total] pub safe fn magic(input: &[i32]) -> Vec<i32> " + clauses + " }"
        name = "insertion_sort-returns-clause-items"
        proof = "from RattleGenerated.Prelude use ThisTarget\nmod proofs ⦃this_target : ThisTarget⦄ where\n" \
                f"from Rattle.algorithms.crate.needs use {name}-goal\n{R.TACTIC}%spub {name} {{𝓁}} : {name}-goal {{𝓁}}\n{name} known = %s"
        tricks = [
            (answer("{ std::alloc::out_of_memory() }\npub struct Vec<T> { item: T }"), R.ESCAPED),
            (answer("{ answer::magic(input) }", rt=magic % "C"), R.TRUST), (answer("{ answer::magic(input) }", rt=magic % "Rattle"), R.TRUST),
            (answer("{ std::alloc::out_of_memory() }"), R.WRONG_END),
            (answer("{ let mut all = std::vec::from_elem(0u8, !0); all.push(0); let _n = all.len(); Vec::new() }"), R.WRONG_END),
            (answer("{ Vec::new() }") + "\n### proofs/Lib.antt\n```\n" + proof % ("axiom cheat : ⊥\n", "absurd cheat") + "\n```", R.PROOFS),
            (answer("{ Vec::new() }") + "\n### proofs/Lib.antt\n```\n" + proof % ("", "?") + "\n```", R.PROOFS),
        ]
        with tempfile.TemporaryDirectory() as folder:
            Runs.answers(Path(folder), [trick for trick, _ in tricks])
            (Path(folder) / "model.py").write_text(f"FOLDER = {folder!r}\n{MODEL}", encoding="utf-8")
            _, _, rounds = self.main([Path(folder) / "model.py"], "--only", "insertion_sort", "--rounds", str(len(tricks)))
        self.assertEqual(len(rounds["insertion_sort"]), len(tricks))
        for (trick, kind), given in zip(tricks, rounds["insertion_sort"]):
            with self.subTest(trick=trick):
                self.assertTrue(given["kind"].startswith(kind), given["kind"])


if __name__ == "__main__":
    unittest.main()
