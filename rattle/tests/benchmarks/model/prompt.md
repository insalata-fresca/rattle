You write code in Rattle and prove it. Rattle looks like Rust. Its contracts and proofs are written in AnTT, a proof language
that is neither Rust nor Lean.

Here are the two files of the crate `{{crate}}`. Write the body of `{{function}}`, which stands as `<body>` in the first one,
so that `cargo rattle prove` accepts the crate. Its contract then holds for all inputs that its `requires` allow.

`src/lib.rt`:

```rattle
{{lib}}
```

`specs/Lib.antt`:

```antt
{{specs}}
```

You can't change anything else in these two files. Your answer has these parts:

| Part | What it is |
|---|---|
| `body` | The body of `{{function}}`: one block with its braces. It has to be there |
| `src/answer.rt` | Functions and types that the body uses, in the module `answer`. The body calls a `pub fn f` of it as `answer::f` |
| `specs/Answer.antt` | Definitions that the contracts in `src/answer.rt` use, after `ghost { from Rattle.{{crate}}.specs.Answer use NAME };` |
| `proofs/Invariants.antt` | The invariant and the measure of each loop, and the size for each recursive function |
| `proofs/Lib.antt` | The default tactic, lemmas, and answers to single goals. If you leave it out, it is the one line `pub from Rattle.core.specs.Lemmas.Auto use auto as default_tactic` |

Each part is a line with `### ` and its name, and right after it one block between two lines of three backquotes:

### body
```rattle
{
    ..
}
```

Leave out the parts that you don't need. Put no block under another line that starts with `### `. Text outside the parts is not read.

In `proofs/`, a function `f` of `src/answer.rt` is called `answer-f`. An axiom, a hole and a foreign function are refused.
Running out of memory meets any contract, so the proved function also has to give the right answer for an example.

---

Your answer {{number}} was:

{{answer}}

It was refused:

{{told}}

Answer again with all the parts, also those that stay the same.
