"""Compare the solutions Conjure Oxide finds for random models with those found by brute force.

python3 check.py --seeds 0-1500 --solver sat
python3 check.py --seeds 0-200 --profile set --rewriter baseline

Unknown options go to `conjure-oxide solve`. The exit code is 1 if any solution set is wrong.
"""

import argparse
import collections
import concurrent.futures as cf
import json
import os
import re
import subprocess
import sys
import tempfile

import essence as M

BINARY = "target/release/conjure-oxide"


def reify(m):
    """Every constraint gets its own boolean, so every assignment is a solution and a wrong value cannot hide."""
    n = M.Model(dict(m.doms), [])
    for i, c in enumerate(m.cons, 1):
        n.doms[f"b{i}"] = M.D("bool", "bool", (False, True))
        n.cons.append(M.E("<->", "bool", (M.E("var", "bool", (f"b{i}",)), c)))
    return n


def read(v, d):
    if d.ty == "int":
        return v
    if d.ty == "bool":
        return v
    if d.ty == "set":
        return M.key(frozenset(v)) if len(set(v)) == len(v) else ("dup", tuple(v))
    if d.ty == "sos":
        return M.key(frozenset(map(frozenset, v)))
    if d.ty == "mats":
        first = min(d.values[0])
        rows = v.items() if isinstance(v, dict) else enumerate(v, first)
        return M.key({int(k): frozenset(x) for k, x in rows})
    if d.ty == "funs":
        return M.key({int(k): frozenset(x) for k, x in (v if isinstance(v, list) else v.items())})
    if d.ty == "mset":
        return M.key(tuple(v))
    if d.ty in ("mat", "matb"):
        if isinstance(v, dict):
            return M.key({int(k): x for k, x in v.items()})
        s = min(d.values[0])
        return M.key({s + i: x for i, x in enumerate(v)})
    if d.ty == "seq":
        if isinstance(v, dict):
            return M.key({int(k): x for k, x in v.items()})
        return M.key({1 + i: x for i, x in enumerate(v)})
    if isinstance(v, list):
        return M.key({k: x for k, x in v})
    return M.key({int(k): x for k, x in v.items()})


def solve(m, solver, flags, timeout=20):
    with tempfile.NamedTemporaryFile("w", suffix=".essence", delete=False) as f:
        f.write(m.text())
    try:
        p = subprocess.run(
            [
                BINARY,
                "solve",
                "-q",
                "-n",
                "all",
                "--output-format",
                "json",
                "--solver",
                solver,
                *flags,
                f.name,
            ],
            capture_output=True,
            text=True,
            timeout=timeout,
        )
    except subprocess.TimeoutExpired:
        return "timeout", ""
    finally:
        os.unlink(f.name)
    if p.returncode:
        t = (p.stderr + p.stdout).replace(f.name, "MODEL")
        return "crash", t
    try:
        sols = json.loads(p.stdout or "[]")
    except ValueError:
        return "badjson", p.stdout[:500] + p.stderr[:300]
    got = [tuple(read(s[n], d) for n, d in m.doms.items()) for s in sols]
    if len(got) != len(set(got)):
        return "duplicates", got
    return "ok", set(got)


def judge(m, solver, flags=()):
    want = m.solutions()
    st, got = solve(m, solver, flags)
    if st == "duplicates":
        if set(got) == want:
            return "duplicates", f"{len(got)} answers, {len(want)} distinct"
        st, got = "ok", set(got)
    if st != "ok":
        return st, got
    if got == want:
        return "same", ""
    miss, extra = sorted(want - got, key=repr), sorted(got - want, key=repr)
    return (
        "WRONG",
        f"names {list(m.doms)}; expected {len(want)}, got {len(got)}; missing {miss[:2]}; extra {extra[:2]}",
    )


def signature(st, info):
    if st in ("same", "timeout", "WRONG", "duplicates"):
        return st
    t = re.sub(r"\x1b\[[0-9;]*m", "", str(info))
    lines = [l.strip() for l in t.splitlines() if l.strip()]
    pick = next((l for l in lines if re.search(r"panicked at", l)), None)
    if pick:
        i = lines.index(pick)
        return (
            "panic "
            + re.sub(r".*panicked at ", "", pick)[:90]
            + " "
            + (lines[i + 1][:110] if i + 1 < len(lines) else "")
        )
    pick = next((l for l in lines if re.search(r"error|Error", l)), lines[0] if lines else "")
    return st + " " + re.sub(r"\d+", "N", pick)[:170]


def work(a):
    seed, profile, solver, plain, flags = a
    m = random_model(seed, profile, plain)
    st, info = judge(m, solver, flags)
    return seed, st, signature(st, info), info


def random_model(seed, profile, plain):
    model = M.model(seed, profile, limit=600)
    return model if plain else reify(model)


def add_common_arguments(parser):
    parser.add_argument("--solver", default="minion", help="minion (default), sat or z3")
    parser.add_argument(
        "--plain", action="store_true", help="assert the constraints instead of recording their values"
    )
    parser.add_argument("--binary", default=BINARY, help=f"the program to test (default: {BINARY})")
    parser.add_argument("--jobs", type=int, default=os.cpu_count(), help="models to run at once")


def main():
    global BINARY
    parser = argparse.ArgumentParser(
        description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter
    )
    parser.add_argument("--seeds", default="0-500", metavar="FIRST-LAST", help="LAST is not included")
    parser.add_argument(
        "--profile", default=",".join(M.PROFILES), help="comma-separated (default: %(default)s)"
    )
    add_common_arguments(parser)
    args, flags = parser.parse_known_args()
    BINARY = args.binary
    first, last = map(int, args.seeds.split("-"))
    wrong = False
    with cf.ProcessPoolExecutor(args.jobs) as pool:
        for profile in args.profile.split(","):
            outcomes = collections.defaultdict(list)
            jobs = [(seed, profile, args.solver, args.plain, flags) for seed in range(first, last)]
            for seed, _, kind, _ in pool.map(work, jobs, chunksize=8):
                outcomes[kind].append(f"{profile}:{seed}")
            for kind, models in sorted(outcomes.items(), key=lambda item: -len(item[1])):
                examples = "" if kind == "same" else " ".join(models[:5])
                print(f"{profile:6} {len(models):5} {kind[:150]}  {examples}")
            wrong |= "WRONG" in outcomes or "duplicates" in outcomes
    sys.exit(wrong)


if __name__ == "__main__":
    main()
