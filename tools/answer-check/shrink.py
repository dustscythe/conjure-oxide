"""Reduce a failing model to a small one that fails in the same way.

python3 shrink.py --solver sat arith:17 mat:108
"""

import argparse
import concurrent.futures as cf
import dataclasses
import itertools
import re

import check
import essence as M

E, D = M.E, M.D


def kids(e):
    """(rebuild, child) for each sub-expression, looking inside comprehension parts too."""
    out = []

    def put(path, x):
        def rebuild(new, path=path):
            def go(a, p):
                l = list(a)
                l[p[0]] = new if len(p) == 1 else go(a[p[0]], p[1:])
                return tuple(l)

            return dataclasses.replace(e, a=go(e.a, path))

        out.append((rebuild, x))

    def walk(a, path):
        for i, x in enumerate(a):
            if isinstance(x, E):
                put(path + (i,), x)
            elif isinstance(x, tuple):
                walk(x, path + (i,))

    walk(e.a, ())
    return out


def fv(e, bound=frozenset()):
    if e.op == "var":
        return {e.a[0]} - bound
    if e.op in M.AGG:
        v, g, c, b = e.a
        s = fv(b, bound | {v}) | (fv(c, bound | {v}) if c is not None else set())
        return s | (fv(g[1], bound) if g[0] == "coll" else set())
    if e.op in ("forAll", "exists"):
        v, g, b = e.a
        return fv(b, bound | {v}) | (fv(g[1], bound) if g[0] == "coll" else set())
    return set().union(*(fv(c, bound) for _, c in kids(e))) if kids(e) else set()


def smaller(e, scope):
    """Simpler expressions of the same type that could stand in for e."""
    if e.op != "lit":
        if e.ty == "int":
            for v in (0, 1, 2):
                yield E("lit", "int", (v,))
        if e.ty == "bool":
            yield E("lit", "bool", (True,))
            yield E("lit", "bool", (False,))
    elif e.ty == "int" and e.a[0] not in (0, 1):
        yield E("lit", "int", (e.a[0] - 1 if e.a[0] > 0 else e.a[0] + 1,))
    if e.ty == "set" and e.op not in ("var", "setlit"):
        yield E("setlit", "set", (E("lit", "int", (1,)),))

    def deep(x):
        for _, c in kids(x):
            yield c
            yield from deep(c)

    for c in deep(e):
        if c.ty == e.ty and fv(c) <= scope:
            yield c
    if e.op in ("sum", "product", "min", "max", "and", "or", "allDiff", "setlit") and len(e.a) > 1:
        for i in range(len(e.a)):
            yield dataclasses.replace(e, a=e.a[:i] + e.a[i + 1 :])
    if e.op in M.AGG:
        v, g, c, b = e.a
        if c is not None:
            yield dataclasses.replace(e, a=(v, g, None, b))
        if g[0] == "range" and g[2] > g[1]:
            yield dataclasses.replace(e, a=(v, ("range", g[1], g[2] - 1), c, b))
            yield dataclasses.replace(e, a=(v, ("range", g[1] + 1, g[2]), c, b))
        if g[0] == "coll":
            yield dataclasses.replace(e, a=(v, ("range", 1, 1), c, b))
    if e.op in ("forAll", "exists"):
        v, g, b = e.a
        if g[0] == "range" and g[2] > g[1]:
            yield dataclasses.replace(e, a=(v, ("range", g[1], g[2] - 1), b))
            yield dataclasses.replace(e, a=(v, ("range", g[1] + 1, g[2]), b))
        if g[0] == "coll":
            yield dataclasses.replace(e, a=(v, ("range", 1, 1), b))
    for rebuild, c in kids(e):
        inner = scope | (
            {e.a[0]}
            if (e.op in M.AGG or e.op in ("forAll", "exists"))
            and c is not (e.a[1][1] if e.a[1][0] == "coll" else None)
            else set()
        )
        for s in smaller(c, inner):
            yield rebuild(s)


def count(e):
    return 1 + sum(count(c) for _, c in kids(e)) + (2 if e.op in M.AGG or e.op in ("forAll", "exists") else 0)


def weight(m):
    return (
        sum(map(count, m.cons)),
        sum(len(d.values) for d in m.doms.values()),
        sum(abs(int(t)) for t in re.findall(r"\d+", m.text())),
    )


def small_doms(d):
    if d.ty == "int":
        for lo, hi in ((d.lo, d.hi - 1), (d.lo + 1, d.hi), (0, 1), (1, 2)):
            if lo <= hi:
                yield D(f"int({lo}..{hi})", "int", tuple(range(lo, hi + 1)), lo, hi)
    if d.ty == "set":
        for lo, hi in ((1, 2), (1, 1), (0, 1)):
            yield D(
                f"set of int({lo}..{hi})",
                "set",
                tuple(
                    frozenset(c)
                    for n in range(hi - lo + 2)
                    for c in itertools.combinations(range(lo, hi + 1), n)
                ),
                lo,
                hi,
            )
    if d.ty in ("mat",):
        for n in (1, 2):
            yield D(
                f"matrix indexed by [int(1..{n})] of int(1..2)",
                "mat",
                tuple(dict(zip(range(1, n + 1), c)) for c in itertools.product((1, 2), repeat=n)),
                1,
                2,
            )


def variants(m):
    for i in range(len(m.cons)):
        if len(m.cons) > 1:
            yield M.Model(m.doms, m.cons[:i] + m.cons[i + 1 :])
    used = set().union(*map(fv, m.cons)) if m.cons else set()
    for n in m.doms:
        if n not in used and len(m.doms) > 1:
            yield M.Model({k: d for k, d in m.doms.items() if k != n}, m.cons)
    scope = set(m.doms)
    for i, c in enumerate(m.cons):
        for s in sorted(smaller(c, scope), key=count):
            yield M.Model(m.doms, m.cons[:i] + [s] + m.cons[i + 1 :])
    for n, d in m.doms.items():
        for e in small_doms(d):
            yield M.Model({**m.doms, n: e}, m.cons)


def shrink(m, solver, flags=(), budget=2500):
    want = check.signature(*check.judge(m, solver, flags))
    kind = want.split(" ")[0] if want in ("WRONG",) else want[:60]
    tries, seen = 0, set()
    while True:
        for v in variants(m):
            t = v.text()
            if weight(v) >= weight(m) or t in seen:
                continue
            seen.add(t)
            tries += 1
            if tries > budget:
                return m, want
            try:
                sig = check.signature(*check.judge(v, solver, flags))
            except Exception:
                continue
            if sig == want or (kind != "WRONG" and sig[:60] == kind):
                m = v
                break
        else:
            return m, want


def reduce_one(job):
    solver, profile, seed, plain, flags = job
    model = check.random_model(seed, profile, plain)
    small, kind = shrink(model, solver, flags)
    detail = str(check.judge(small, solver, flags)[1])[-400:]
    return f"### {profile}:{seed} {kind}\n{small.text()}{detail}"


def main():
    parser = argparse.ArgumentParser(
        description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter
    )
    parser.add_argument("models", nargs="+", metavar="PROFILE:SEED")
    check.add_common_arguments(parser)
    args, flags = parser.parse_known_args()
    check.BINARY = args.binary
    jobs = []
    for name in args.models:
        profile, seed = name.split(":")
        jobs.append((args.solver, profile, int(seed), args.plain, flags))
    with cf.ProcessPoolExecutor(args.jobs) as pool:
        for report in pool.map(reduce_one, jobs):
            print(report, flush=True)


if __name__ == "__main__":
    main()
