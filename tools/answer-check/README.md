# Answer check

These scripts generate small random Essence models, find every solution by brute force, and compare
the result with `conjure-oxide solve -n all`. They need Python 3.11 and a built `conjure-oxide`.

```sh
cargo build --release
python3 tools/answer-check/check.py --seeds 0-1500
python3 tools/answer-check/check.py --seeds 0-200 --solver sat
python3 tools/answer-check/check.py --seeds 0-200 --profile set --rewriter baseline
```

Each line of output is one kind of result and how many models gave it.

```text
mat     1499 same
mat        1 WRONG  mat:108
```

To see the smallest model that still fails in the same way, pass its name to `shrink.py`.

```sh
python3 tools/answer-check/shrink.py mat:108
```

## How it works

For each constraint `c` the model gets a new variable `b` and the constraint `b <-> c`. Every
assignment is then a solution, with the value of `c` next to it. A constraint that is wrong for one
assignment shows up even if another constraint would have excluded that assignment. Use `--plain` to
assert the constraints as they are.

`essence.py` evaluates the constraints itself. It shares no code with Oxide, so a mistake in Oxide's
evaluator cannot hide. An undefined term makes the smallest Boolean expression around it false: for
`x = 0`, `1 / x > 0` is false and `!(1 / x > 0)` is true.

The profiles are `arith`, `mat`, `set`, `fun`, `nest` and `mix`. The generator covers integers, Booleans,
sets, multisets, matrices, sequences and functions. `nest` adds matrices, functions and sets of sets.
It leaves out tuples, records, variants, relations, partitions, permutations and enumerated types.
