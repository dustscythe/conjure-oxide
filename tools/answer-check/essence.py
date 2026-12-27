"""Random Essence models, and their solutions found by trying every assignment.

This is a separate reading of the language: it shares no code with Conjure or Conjure Oxide. An
undefined term, e.g. `x / 0` or an index that is out of range, makes the smallest Boolean expression
around it false.
"""

import itertools
import random
from dataclasses import dataclass


class Undef(Exception):
    pass


# ---------- expressions: (op, type, args). Types: int, bool, set, mset, seq, mat and fun, matb and funb
# (of bool), and mats, funs and sos (matrix, function and set of sets)
@dataclass(frozen=True)
class E:
    op: str
    ty: str
    a: tuple = ()

    def __str__(self):
        return show(self)


def show(e):
    o, a = e.op, e.a
    if o == "lit":
        return (
            str(a[0])
            if e.ty == "int" and a[0] >= 0
            else (f"({a[0]})" if e.ty == "int" else str(a[0]).lower())
        )
    if o == "var":
        return a[0]
    if o in BIN:
        return f"({show(a[0])} {BIN[o]} {show(a[1])})"
    if o == "neg":
        return f"(-{show(a[0])})"
    if o == "not":
        return f"!({show(a[0])})"
    if o == "abs":
        return f"|{show(a[0])}|"
    if o == "card":
        return f"|{show(a[0])}|"
    if o == "toInt":
        return f"toInt({show(a[0])})"
    if o in ("sum", "product", "min", "max", "and", "or", "xor", "allDiff"):
        return (
            f"{'allDifferent' if o == 'allDiff' else o}([{', '.join(map(show, a))}])"
            if a
            else f"{o}([] : `matrix indexed by [int(1..0)] of {'int(0)' if o in ('sum', 'product', 'min', 'max', 'allDiff') else 'bool'}`)"
        )
    if o in AGG:  # aggregated comprehension: (var, gen, guard|None, body)
        v, g, c, b = a
        gen = f"{v} : int({g[1]}..{g[2]})" if g[0] == "range" else f"{v} <- {show(g[1])}"
        return f"{AGG[o]}([{show(b)} | {gen}{', ' + show(c) if c is not None else ''}])"
    if o in ("forAll", "exists"):
        v, g, b = a
        return (
            f"({o} {v} : int({g[1]}..{g[2]}) . {show(b)})"
            if g[0] == "range"
            else f"({o} {v} in {show(g[1])} . {show(b)})"
        )
    if o == "aggset":
        return f"{a[0]}({show(a[1])})"
    if o == "idx":
        return f"{show(a[0])}[{show(a[1])}]"
    if o == "app":
        return f"{show(a[0])}({show(a[1])})"
    if o == "image":
        return f"image({show(a[0])}, {show(a[1])})"
    if o == "setlit":
        return "{" + ", ".join(map(show, a)) + "}"
    if o == "freq":
        return f"freq({show(a[0])}, {show(a[1])})"
    if o in ("defined", "range", "toSet", "alldiffm", "preImage"):
        return f"{'allDifferent' if o == 'alldiffm' else o}({', '.join(map(show, a))})"
    raise KeyError(o)


BIN = {
    "+": "+",
    "-": "-",
    "*": "*",
    "/": "/",
    "%": "%",
    "**": "**",
    "=": "=",
    "!=": "!=",
    "<": "<",
    "<=": "<=",
    ">": ">",
    ">=": ">=",
    "/\\": "/\\",
    "\\/": "\\/",
    "->": "->",
    "<->": "<->",
    "in": "in",
    "subset": "subset",
    "subsetEq": "subsetEq",
    "union": "union",
    "intersect": "intersect",
    "minus": "-",
    "seteq": "=",
    "setne": "!=",
    "supsetEq": "supsetEq",
    "supset": "supset",
    "<lex": "<lex",
    "<=lex": "<=lex",
    "funeq": "=",
}
AGG = {
    "sumc": "sum",
    "productc": "product",
    "andc": "and",
    "orc": "or",
    "minc": "min",
    "maxc": "max",
    "alldiffc": "allDifferent",
}


def fdiv(x, y):
    if y == 0:
        raise Undef
    return x // y


def fmod(x, y):
    if y == 0:
        raise Undef
    return x - y * (x // y)


def fpow(x, y):
    if y < 0 or (x == 0 and y == 0) or y > 40:
        raise Undef
    return x**y


def ev(e, env):
    """The value of an expression; raises Undef when an int, set or other non-boolean term has none."""
    if e.ty == "bool":
        try:
            return evb(e, env)
        except Undef:
            return False
    o, a = e.op, e.a
    if o == "lit":
        return a[0]
    if o == "var":
        return env[a[0]]
    if o == "neg":
        return -ev(a[0], env)
    if o == "abs":
        return abs(ev(a[0], env))
    if o == "toInt":
        return int(ev(a[0], env))
    if o == "card":
        v = ev(a[0], env)
        return len(v)
    if o in ("+", "-", "*", "/", "%", "**"):
        x, y = ev(a[0], env), ev(a[1], env)
        return {
            "+": lambda: x + y,
            "-": lambda: x - y,
            "*": lambda: x * y,
            "/": lambda: fdiv(x, y),
            "%": lambda: fmod(x, y),
            "**": lambda: fpow(x, y),
        }[o]()
    if o in ("sum", "product", "min", "max"):
        return agg(o, [ev(x, env) for x in a])
    if o in ("sumc", "productc", "minc", "maxc"):
        return agg(AGG[o], comp(a, env))
    if o == "aggset":
        return agg(a[0], list(elements(ev(a[1], env))))
    if o == "idx":
        m, i = ev(a[0], env), ev(a[1], env)
        if i not in m:
            raise Undef
        return m[i]
    if o in ("app", "image"):
        f, i = ev(a[0], env), ev(a[1], env)
        if i not in f:
            raise Undef
        return f[i]
    if o == "setlit":
        return frozenset(ev(x, env) for x in a)
    if o == "union":
        return ev(a[0], env) | ev(a[1], env)
    if o == "intersect":
        return ev(a[0], env) & ev(a[1], env)
    if o == "minus":
        return ev(a[0], env) - ev(a[1], env)
    if o == "freq":
        m, x = ev(a[0], env), ev(a[1], env)
        return sum(1 for y in m if y == x)
    if o == "defined":
        return frozenset(ev(a[0], env))
    if o == "range":
        return frozenset(ev(a[0], env).values())
    if o == "toSet":
        return frozenset(elements(ev(a[0], env)))
    if o == "preImage":
        f, x = ev(a[0], env), ev(a[1], env)
        return frozenset(k for k, v in f.items() if v == x)
    raise KeyError(o)


def elements(v):
    return v.values() if isinstance(v, dict) else v


def agg(o, xs):
    if o == "sum":
        return sum(xs)
    if o == "product":
        r = 1
        for x in xs:
            r *= x
        return r
    if not xs:
        raise Undef
    return min(xs) if o == "min" else max(xs)


def gen_values(g, env):
    if g[0] == "range":
        return range(g[1], g[2] + 1)
    v = ev(g[1], env)
    return list(elements(v)) if not isinstance(v, dict) else list(v.values())


def comp(a, env):
    v, g, c, b = a
    out = []
    for x in gen_values(g, env):
        e2 = {**env, v: x}
        if c is None or ev(c, e2):
            out.append(ev(b, e2))
    return out


def evb(e, env):
    o, a = e.op, e.a
    if o == "lit":
        return a[0]
    if o == "var":
        return env[a[0]]
    if o == "not":
        return not ev(a[0], env)
    if o in ("/\\", "\\/", "->", "<->"):
        x, y = ev(a[0], env), ev(a[1], env)
        return {"/\\": x and y, "\\/": x or y, "->": (not x) or y, "<->": x == y}[o]
    if o in ("=", "!=", "<", "<=", ">", ">="):
        x, y = ev(a[0], env), ev(a[1], env)
        return {"=": x == y, "!=": x != y, "<": x < y, "<=": x <= y, ">": x > y, ">=": x >= y}[o]
    if o in ("seteq", "funeq"):
        return norm(ev(a[0], env)) == norm(ev(a[1], env))
    if o == "setne":
        return norm(ev(a[0], env)) != norm(ev(a[1], env))
    if o == "in":
        x, s = ev(a[0], env), ev(a[1], env)
        return x in s
    if o in ("subset", "subsetEq", "supset", "supsetEq"):
        x, y = ev(a[0], env), ev(a[1], env)
        return {"subset": x < y, "subsetEq": x <= y, "supset": x > y, "supsetEq": x >= y}[o]
    if o == "and":
        return all([ev(x, env) for x in a])
    if o == "or":
        return any([ev(x, env) for x in a])
    if o == "xor":
        return sum(ev(x, env) for x in a) % 2 == 1
    if o == "allDiff":
        xs = [ev(x, env) for x in a]
        return len(set(xs)) == len(xs)
    if o == "alldiffm":
        xs = list(ev(a[0], env).values())
        return len(set(xs)) == len(xs)
    if o == "andc":
        return all(comp(a, env))
    if o == "orc":
        return any(comp(a, env))
    if o == "alldiffc":
        xs = comp(a, env)
        return len(set(xs)) == len(xs)
    if o == "forAll":
        v, g, b = a
        return all([ev(b, {**env, v: x}) for x in gen_values(g, env)])
    if o == "exists":
        v, g, b = a
        return any([ev(b, {**env, v: x}) for x in gen_values(g, env)])
    if o == "idx":
        m, i = ev(a[0], env), ev(a[1], env)
        if i not in m:
            raise Undef
        return m[i]
    if o in ("app", "image"):
        f, i = ev(a[0], env), ev(a[1], env)
        if i not in f:
            raise Undef
        return f[i]
    if o in ("<lex", "<=lex"):
        x, y = list(ev(a[0], env).values()), list(ev(a[1], env).values())
        return x < y if o == "<lex" else x <= y
    raise KeyError(o)


def norm(v):
    return tuple(sorted(v.items())) if isinstance(v, dict) else v


# ---------- domains: values are python objects
@dataclass(frozen=True)
class D:
    text: str
    ty: str  # int, bool, set, mset, seq, fun, mat, matb, funb
    values: tuple
    lo: int = 0
    hi: int = 0


def fz(d):
    return d  # dicts stay dicts; solutions are normalised for comparison


def rand_int_dom(r, small=False):
    lo = r.choice([-2, -1, 0, 0, 1, 1])
    hi = lo + r.randint(1, 2 if small else 3)
    if r.random() < 0.15:
        extra = hi + r.randint(2, 3)
        return D(f"int({lo}..{hi}, {extra})", "int", tuple(range(lo, hi + 1)) + (extra,), lo, extra)
    return D(f"int({lo}..{hi})", "int", tuple(range(lo, hi + 1)), lo, hi)


def rand_dom(r, kinds):
    k = r.choice(kinds)
    if k == "int":
        return rand_int_dom(r)
    if k == "bool":
        return D("bool", "bool", (False, True))
    d = rand_int_dom(r, True)
    if k == "set":
        att = r.choice(["", "(minSize 1) ", "(maxSize 2) ", "(size 2) ", "(size 1) "])
        ok = {
            "": lambda n: True,
            "(minSize 1) ": lambda n: n >= 1,
            "(maxSize 2) ": lambda n: n <= 2,
            "(size 2) ": lambda n: n == 2,
            "(size 1) ": lambda n: n == 1,
        }[att]
        vs = tuple(
            frozenset(c)
            for n in range(len(d.values) + 1)
            if ok(n)
            for c in itertools.combinations(d.values, n)
        )
        return D(f"set {att}of {d.text}", "set", vs, d.lo, d.hi)
    if k == "mset":
        n = r.randint(1, 2)
        exact = r.random() < 0.5
        vs = tuple(
            tuple(c)
            for m in ([n] if exact else range(n + 1))
            for c in itertools.combinations_with_replacement(sorted(d.values), m)
        )
        return D(f"mset ({'size' if exact else 'maxSize'} {n}) of {d.text}", "mset", vs, d.lo, d.hi)
    if k in ("mat", "matb"):
        n = r.randint(1, 3)
        start = r.choice([0, 1, 1, 1, 2])
        idx = range(start, start + n)
        ev_ = (False, True) if k == "matb" else d.values
        vs = tuple(dict(zip(idx, c)) for c in itertools.product(ev_, repeat=n))
        return D(
            f"matrix indexed by [int({start}..{start + n - 1})] of {'bool' if k == 'matb' else d.text}",
            k,
            vs,
            d.lo,
            d.hi,
        )
    if k == "seq":
        n = r.randint(1, 2)
        exact = r.random() < 0.4
        vs = tuple(
            dict(zip(range(1, m + 1), c))
            for m in ([n] if exact else range(n + 1))
            for c in itertools.product(d.values, repeat=m)
        )
        return D(f"sequence ({'size' if exact else 'maxSize'} {n}) of {d.text}", "seq", vs, d.lo, d.hi)
    if k in ("fun", "funb"):
        a = r.choice([(1, 2), (0, 1), (1, 3), (0, 2)])
        dom = range(a[0], a[1] + 1)
        ev_ = (False, True) if k == "funb" else d.values
        att = r.choice(["", "(total) ", "(total) ", "(injective) ", "(minSize 1) ", "(maxSize 1) "])
        vs = []
        for sub in itertools.product((None,) + tuple(ev_), repeat=len(dom)):
            f = {i: v for i, v in zip(dom, sub) if v is not None}
            if att == "(total) " and len(f) < len(dom):
                continue
            if att == "(injective) " and len(set(f.values())) < len(f):
                continue
            if att == "(minSize 1) " and len(f) < 1:
                continue
            if att == "(maxSize 1) " and len(f) > 1:
                continue
            vs.append(f)
        return D(
            f"function {att}int({a[0]}..{a[1]}) --> {'bool' if k == 'funb' else d.text}",
            k,
            tuple(vs),
            d.lo,
            d.hi,
        )
    if k in ("funs", "mats", "sos"):
        att = r.choice(["", "(size 1) ", "(maxSize 1) ", "(minSize 1) "])
        lim = {"": (0, 9), "(size 1) ": (1, 1), "(maxSize 1) ": (0, 1), "(minSize 1) ": (1, 9)}[att]
        d = D(f"int({d.lo}..{d.lo + 1})", "int", (d.lo, d.lo + 1), d.lo, d.lo + 1)
        sets = tuple(
            frozenset(c)
            for n in range(3)
            if lim[0] <= n <= lim[1]
            for c in itertools.combinations(d.values, n)
        )
        inner = f"set {att}of {d.text}"
        if k == "sos":
            n = r.randint(1, 2)
            vs = tuple(frozenset(c) for m in range(n + 1) for c in itertools.combinations(sets, m))
            return D(f"set (maxSize {n}) of {inner}", k, vs, d.lo, d.hi)
        start = r.choice([0, 1, 1])
        idx = (start, start + 1)
        if k == "mats":
            return D(
                f"matrix indexed by [int({start}..{start + 1})] of {inner}",
                k,
                tuple(dict(zip(idx, c)) for c in itertools.product(sets, repeat=2)),
                d.lo,
                d.hi,
            )
        total = r.random() < 0.5
        vs = tuple(
            {i: v for i, v in zip(idx, c) if v is not None}
            for c in itertools.product(sets if total else (None,) + sets, repeat=2)
        )
        return D(
            f"function {'(total) ' if total else ''}int({start}..{start + 1}) --> {inner}", k, vs, d.lo, d.hi
        )
    raise KeyError(k)


# ---------- random expressions
class Gen:
    def __init__(s, r, vars_):
        s.r = r
        s.vars = vars_
        s.n = 0

    def of(s, *tys, env):
        return [E("var", t, (n,)) for n, t in env.items() if t in tys]

    def int(s, d, env):
        r = s.r
        if d <= 0 or r.random() < 0.15:
            vs = s.of("int", env=env)
            return r.choice(vs) if vs and r.random() < 0.72 else E("lit", "int", (r.randint(-2, 4),))
        opts = ["bin"] * 6 + ["neg", "abs", "toInt", "agg", "agg", "comp", "comp", "comp"]
        for t, o in (
            ("set", ["card", "aggset", "aggset"]),
            ("mset", ["card", "aggset", "freq"]),
            ("mat", ["idx"] * 3 + ["aggset"]),
            ("seq", ["app", "card", "aggset"]),
            ("fun", ["app", "app", "image", "card"]),
        ):
            if s.of(t, env=env):
                opts += o
        o = r.choice(opts)
        if o == "bin":
            op = r.choice(["+", "-", "*", "+", "-", "*", "/", "%", "/", "%", "**"])
            return E(
                op,
                "int",
                (
                    s.int(d - 1, env),
                    s.int(d - 1, env)
                    if op != "**"
                    else (E("lit", "int", (r.randint(0, 3),)) if r.random() < 0.5 else s.int(d - 2, env)),
                ),
            )
        if o in ("neg", "abs"):
            return E(o, "int", (s.int(d - 1, env),))
        if o == "toInt":
            return E(o, "int", (s.bool(d - 1, env),))
        if o == "agg":
            return E(
                r.choice(["sum", "product", "min", "max"]),
                "int",
                tuple(s.int(d - 1, env) for _ in range(r.randint(1, 3))),
            )
        if o == "comp":
            return s.comp(r.choice(["sumc", "sumc", "productc", "minc", "maxc"]), "int", d, env)
        if o == "card":
            return E("card", "int", (s.coll(d - 1, env, ("set", "mset", "seq", "fun")),))
        if o == "aggset":
            c = r.choice(s.of("set", "mset", "mat", env=env) or [s.set(d - 1, env)])
            return E("aggset", "int", (r.choice(["sum", "min", "max", "product"]), c))
        if o == "freq":
            return E("freq", "int", (r.choice(s.of("mset", env=env)), s.int(d - 1, env)))
        if o == "idx":
            return E("idx", "int", (r.choice(s.of("mat", env=env)), s.int(d - 1, env)))
        if o == "app":
            return E("app", "int", (r.choice(s.of("seq", "fun", env=env)), s.int(d - 1, env)))
        if o == "image":
            return E("image", "int", (r.choice(s.of("fun", env=env)), s.int(d - 1, env)))

    def coll(s, d, env, tys):
        vs = s.of(*[t for t in tys if t != "set"], env=env)
        return s.r.choice(vs) if vs and s.r.random() < 0.5 else s.set(d, env)

    def set(s, d, env):
        r = s.r
        vs = s.of("set", env=env)
        fs = s.of("fun", env=env)
        ms = s.of("mset", env=env)
        ns = s.of("funs", "mats", env=env)
        if ns and r.random() < 0.5:
            n = r.choice(ns)
            return E(
                "idx" if n.ty == "mats" else r.choice(["app", "image"]), "set", (n, s.int(min(d - 1, 1), env))
            )
        if d <= 0 or r.random() < 0.35:
            if vs and r.random() < 0.8:
                return r.choice(vs)
            if fs and r.random() < 0.6:
                return E(r.choice(["defined", "range"]), "set", (r.choice(fs),))
            if ms and r.random() < 0.5:
                return E("toSet", "set", (r.choice(ms),))
            return E("setlit", "set", tuple(s.int(max(d, 0), env) for _ in range(r.randint(1, 3))))
        if fs and r.random() < 0.15:
            return E("preImage", "set", (r.choice(fs), s.int(d - 1, env)))
        return E(r.choice(["union", "intersect", "minus"]), "set", (s.set(d - 1, env), s.set(d - 1, env)))

    def comp(s, op, ty, d, env):
        r = s.r
        s.n += 1
        v = f"i{s.n}"
        cs = s.of("set", "mset", "mat", env=env)
        if cs and r.random() < 0.35:
            g = ("coll", r.choice(cs) if r.random() < 0.8 else s.set(1, env))
        else:
            lo = r.randint(-1, 1)
            g = ("range", lo, lo + r.randint(0, 2))
        e2 = {**env, v: "int"}
        guard = s.bool(min(d - 1, 1), e2) if r.random() < 0.45 else None
        body = (
            s.int(d - 1, e2) if op in ("sumc", "productc", "minc", "maxc", "alldiffc") else s.bool(d - 1, e2)
        )
        return E(op, ty, (v, g, guard, body))

    def bool(s, d, env):
        r = s.r
        if d <= 0:
            vs = s.of("bool", env=env)
            if vs and r.random() < 0.5:
                return r.choice(vs)
            return E(r.choice(["=", "!=", "<", "<=", ">", ">="]), "bool", (s.int(0, env), s.int(0, env)))
        opts = (
            ["cmp"] * 6
            + ["conn"] * 4
            + ["not", "agg", "comp", "comp", "quant", "quant", "alldiff", "alldiffc"]
        )
        for t, o in (
            ("set", ["in", "in", "sub", "seteq"]),
            ("mat", ["alldiffm"]),
            ("matb", ["idxb", "idxb"]),
            ("funb", ["appb", "appb"]),
            ("fun", ["in", "seteq"]),
            ("funs", ["in", "sub", "seteq", "seteq"]),
            ("mats", ["in", "sub", "seteq", "seteq"]),
            ("sos", ["insos", "insos", "quants", "quants"]),
        ):
            if s.of(t, env=env):
                opts += o
        o = r.choice(opts)
        if o == "cmp":
            return E(
                r.choice(["=", "!=", "<", "<=", ">", ">="]), "bool", (s.int(d - 1, env), s.int(d - 1, env))
            )
        if o == "conn":
            return E(r.choice(["/\\", "\\/", "->", "<->"]), "bool", (s.bool(d - 1, env), s.bool(d - 1, env)))
        if o == "not":
            return E("not", "bool", (s.bool(d - 1, env),))
        if o == "agg":
            return E(
                r.choice(["and", "or"]), "bool", tuple(s.bool(d - 1, env) for _ in range(r.randint(1, 3)))
            )
        if o == "comp":
            return s.comp(r.choice(["andc", "orc"]), "bool", d, env)
        if o == "alldiffc":
            return s.comp("alldiffc", "bool", d, env)
        if o == "alldiff":
            return E("allDiff", "bool", tuple(s.int(d - 1, env) for _ in range(r.randint(2, 3))))
        if o == "quant":
            s.n += 1
            v = f"q{s.n}"
            cs = s.of("set", env=env)
            if cs and r.random() < 0.4:
                g = ("coll", r.choice(cs))
            else:
                lo = r.randint(-1, 1)
                g = ("range", lo, lo + r.randint(0, 2))
            return E(r.choice(["forAll", "exists"]), "bool", (v, g, s.bool(d - 1, {**env, v: "int"})))
        if o == "insos":
            return E("in", "bool", (s.set(d - 1, env), r.choice(s.of("sos", env=env))))
        if o == "quants":
            s.n += 1
            v = f"q{s.n}"
            return E(
                r.choice(["forAll", "exists"]),
                "bool",
                (v, ("coll", r.choice(s.of("sos", env=env))), s.bool(d - 1, {**env, v: "set"})),
            )
        if o == "in":
            return E("in", "bool", (s.int(d - 1, env), s.set(d - 1, env)))
        if o == "sub":
            return E(
                r.choice(["subset", "subsetEq", "supset", "supsetEq"]),
                "bool",
                (s.set(d - 1, env), s.set(d - 1, env)),
            )
        if o == "seteq":
            return E(r.choice(["seteq", "setne"]), "bool", (s.set(d - 1, env), s.set(d - 1, env)))
        if o == "alldiffm":
            return E("alldiffm", "bool", (r.choice(s.of("mat", env=env)),))
        if o == "lex":
            ms = s.of("mat", env=env)
            return E(r.choice(["<lex", "<=lex"]), "bool", (r.choice(ms), r.choice(ms)))
        if o == "idxb":
            return E("idx", "bool", (r.choice(s.of("matb", env=env)), s.int(d - 1, env)))
        if o == "appb":
            return E("app", "bool", (r.choice(s.of("funb", env=env)), s.int(d - 1, env)))


@dataclass
class Model:
    doms: dict
    cons: list

    def text(s):
        return (
            "language Essence 1.3\n"
            + "".join(f"find {n} : {d.text}\n" for n, d in s.doms.items())
            + ("such that\n    " + ",\n    ".join(show(c) for c in s.cons) + "\n" if s.cons else "")
        )

    def size(s):
        n = 1
        for d in s.doms.values():
            n *= len(d.values)
        return n

    def solutions(s):
        names = list(s.doms)
        out = set()
        for vals in itertools.product(*(d.values for d in s.doms.values())):
            env = dict(zip(names, vals))
            if all(ev(c, env) for c in s.cons):
                out.add(tuple(key(env[n]) for n in names))
        return out


def key(v):
    if isinstance(v, bool):
        return v
    if isinstance(v, dict):
        return ("m",) + tuple(sorted((k, key(x)) for k, x in v.items()))
    if isinstance(v, frozenset):
        return ("s",) + tuple(sorted(map(key, v)))
    if isinstance(v, tuple):
        return ("b",) + tuple(sorted(v))
    return v


PROFILES = {
    "arith": ["int", "int", "int", "bool"],
    "mat": ["int", "mat", "matb", "bool"],
    "set": ["int", "set", "set"],
    "fun": ["int", "fun", "funb", "seq"],
    "nest": ["int", "set", "funs", "mats", "sos"],
    "mix": ["int", "bool", "set", "mset", "mat", "matb", "seq", "fun", "funb"],
}


def model(seed, profile, limit=3000, depth=None):
    r = random.Random(f"{seed}-{profile}")
    while True:
        doms = {f"x{i}": rand_dom(r, PROFILES[profile]) for i in range(1, r.randint(2, 4) + 1)}
        doms = {n: d for n, d in doms.items() if d.values}
        m = Model(doms, [])
        if doms and m.size() <= limit:
            break
    env = {n: d.ty for n, d in doms.items()}
    g = Gen(r, doms)
    m.cons = [g.bool(depth or r.randint(1, 3), env) for _ in range(r.randint(1, 2))]
    return m
