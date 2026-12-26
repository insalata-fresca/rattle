# Let a model try these tasks

[`run.py`](run.py) asks one language model to write and prove each function of [`tasks.json`](tasks.json) in Rattle, and counts
what is proved. It is for [#447](https://github.com/rattle-foundation/rattle/issues/447), and goes about it as
[AlgoVeri](https://arxiv.org/abs/2602.09464) ([code](https://github.com/haoyuzhao123/algoveri)) does: by default 15 answers
for each task, and after a refusal the model gets what the tools said, up to 20,000 characters. The tasks are the
[five contracts](../README.md) in the folder above, and not yet the [77](../../../examples/algoveri/README.md) that came later.
No model has been run yet, so there is no score.

## Try it without a model

You need Linux on x86-64 with AVX2, Python 3.10 or newer, Docker or Podman, and the unpacked Linux package of a release that has
`cargo rattle contracts`, which is preview 3 or newer. Git is only asked for the commit and for the files that differ from it, which are
`null` in the record without it. [`stand_in.py`](stand_in.py) stands in for a model: it knows an answer to each task.

```sh
cd rattle/tests/benchmarks/model
python3 run.py --compiler ~/rattle-x86_64-linux --out ~/stand-in --model stand-in --model-command "python3 $PWD/stand_in.py"
```

It takes about ten minutes. With preview 3 it printed this, and the times vary:

```text
bubble_sort: ready
insertion_sort: ready
linear_search: ready
stack_pop: ready
bst_search: ready
bubble_sort: answer 1: proved (0.1 s and 67.3 s)
insertion_sort: answer 1: proved (0.1 s and 73.0 s)
linear_search: answer 1: proved (0.0 s and 71.0 s)
stack_pop: answer 1: proved (0.0 s and 56.9 s)
bst_search: answer 1: proved (0.0 s and 68.6 s)

stand-in proved 5 of 5 tasks (100 %), at most 15 answers for each, no guide
    5  proved with answer 1
The model may have seen this repository, and with it the solutions, in its training.
Nobody judged whether a body is the algorithm that its task names, so compare with the paper's first number: all that was proved.
The paper has 77 tasks and gives each in words too. Here there are 5 tasks, without those words.
```

With Podman add `--docker podman`. `--image` takes another image than `python:3.12-slim`. It needs Python 3.11 or newer.

## Ask a real model

`--model-command` is any command that reads a prompt on standard input and prints the answer. It is split into words as a shell does,
and starts without a shell in an empty folder. Each prompt holds all that was said before, so the command needs no memory.

- `--model` is the exact name and version of the model, for the record.
- **Switch off all tools of the command.** One that can read files or the web can find the solutions in this repository.
- The command is written down, so keep keys in the environment. It gets the whole environment, and the container gets nothing of it.
- If the command fails, prints nothing or takes more than an hour, that is no answer. The task has no result then, and the next one is tried.
  Start the same line again, and it asks the same question. There is no score before each task has a result.
- `--guide FILE` puts a text before each prompt, such as [the guide for agents](../../../../stack/cargo-rattle/for-agents/GUIDE.md).
  The score names it. Such a text can hold worked examples with proofs. Without it the model reads a short explanation of the parts of an answer,
  and no worked example.
- `--only bubble_sort,stack_pop` tries some tasks. One process uses a folder at a time.

## What the model sees, and what counts

The first prompt is [`prompt.md`](prompt.md) with `src/lib.rt` and `specs/Lib.antt` of the task. All other functions, all bodies and all comments
are left out. The imports, the types and their models stay, and of the definitions those that `tasks.json` lists. The model writes the body, and
helpers and proofs in files of their own.

What is proved in the end is made of the original files. `src/lib.rt` loses the other functions and gets the new body, at the places that
`cargo rattle contracts` gives, and a last line `mod answer;`. All else in it stays as it is, to the byte. `specs/Lib.antt` gets a first line,
`pub mod Answer`. An answer is first tried with the files as the model sees them, since the tools' messages can name what is hidden, and then
with the original ones. If only those refuse it, the model is told that and no more. An answer counts if all of this holds with both:

1. `cargo rattle contracts` finds the body exactly where the script put it, and lists all that is around it as before. So the contract is still
   the one that was asked for.
2. Nothing is taken on trust, as a foreign function would be.
3. `cargo rattle prove` proves the function and a small program that calls it.
4. That proved program prints the right answer. A body that always runs out of memory [meets any contract](../../../docs/THREAT_MODEL_DETAILS.md),
   so a proof alone is not enough. The model is told that the example failed, and not what it is. An example that takes more than ten minutes
   has failed too.

Before a model is asked, each task is tried with such a body, with both versions of the files. It has to be proved, and its example has to fail.
Else the run stops.

A refusal counts at once if the tools say so to the end, also if a tactic gave up after some time. If the list of contracts or the proof comes to no
verdict, since it crashes, meets a limit of the container or takes more than ten minutes, that body is tried again, and if it is still proved, the
answer once more. Only if it ends like that twice does it count as refused. An example that fails counts at once.
If the tools don't work, or can't even start, nothing is said of the answer. Start the same line again when they are mended, and it judges that
answer first, before it asks for another one.

What a model wrote runs only in a container with no network, 4 CPUs (`--cpus`) and 8 GB of memory.

## What is written down

`run.json` holds what the number hangs on. A folder goes on only if all of it but the date is the same.

- The model's name and its command, the number of answers, the limits, the command that runs containers, the image's name and what `VERSION` says
  in the compiler package. These are texts: no hash is taken of the model's command, of the image or of the compiler.
- The SHA-256 of `run.py`, `prompt.md`, `tasks.json`, the guide, and `Rattle.json`, `src/lib.rt` and `specs/Lib.antt` of each package.
- The commit of this repository and the tracked files that differ from it.

`TASK.json` holds the first prompt and for each answer what the model printed, the result, what the model was told, what it wasn't told, and the seconds.
An answer is written down before it is judged. If the script is stopped after the model printed and before that, it asks again: nobody saw or
judged that answer.

The last lines give the five most common reasons why tasks failed, one for each task, from its last answer. It is a loop without an invariant if there
is one, since other goals follow from that, and else the first goal or error that the compiler printed. They are there to show what the language or
its messages could do better.

## What a score doesn't show

- **The model may have seen the solutions.** They are in this public repository, so they may be in its training. A prompt can't change that.
- **Nobody judges the algorithm.** `bubble_sort` and `insertion_sort` have the same contract, and either body meets both. The paper gives two numbers, and
  a language model judged for the second one whether the code is the algorithm that was asked for. Compare with the first one.
- **It isn't the paper's test.** The paper has 77 tasks and there are five here. The paper describes each task in words too, and this
  doesn't. Here an answer also has to print the right answer for an example.
  In its table 2, GPT-5.3 Codex had only 8 answers for each task, and the best numbers for Lean come from ten tries of 15 answers.
- **Each task is tried once.** Another run of the same model can end otherwise.
- **There is one example program for each task.** A body that gives the right answer there and runs out of memory for other inputs would count.

## Add a task

Put the contract into a package as [the five](../README.md) are. In `tasks.json` name the function by its path in `cargo rattle contracts`,
without the crate: a method is `impl-Stack::pop`. List the definitions that the contract needs, directly or through one another, and an example
whose `requires` the default tactic proves, and put an answer into `answers/`. Then run the stand-in and read the prompt in `TASK.json`:
types, constants and macros are not cut out, so none of them may give the solution away.

The run stops if what is shown has the word `fn` more than once, as with a function for tests only, which the compiler's list lacks. It also stops
if the contract is listed in another way without the comments, or if the script can't be sure what is a comment.

The tests take a few seconds and need no compiler. With `RATTLE_COMPILER` set they also run the known answers and tricks through real containers:

```sh
python3 -B -m unittest discover -s rattle/tests/benchmarks/model
```
