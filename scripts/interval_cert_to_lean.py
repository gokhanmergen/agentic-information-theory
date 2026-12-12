#!/usr/bin/env python3
"""Turn a rational interval-arithmetic certificate into a kernel-checked Lean 4 proof.

Usage
-----
    python3 scripts/interval_cert_to_lean.py CERT.json -o lean/InfoTheory/PaperProofs/<Out>.lean
    python3 scripts/interval_cert_to_lean.py CERT.json --check     # search/verify only, no output

The output imports `InfoTheory.PaperProofs.IntervalCertSupport` and proves every claim with
`decide +kernel` side conditions on rational literals (no `native_decide`, no extra axioms).
Build it with `lake build <module>` and replay it with `lake env leanchecker <module>`.
Pure Python 3 standard library (``fractions``, ``decimal``, ``ast``, ``json``); deterministic:
the same JSON always yields the same Lean file.

Certificate format (JSON)
-------------------------
    {
      "module": "InfoTheory.PaperProofs.IntervalCertDemoFooSupport.Cert",  # Lean module name
      "doc": "one-paragraph description copied into the module docstring",
      "certificates": [ CERT, ... ]
    }

Each CERT is::

    {
      "name": "r_third_lt",                 # Lean namespace / theorem stem (identifier)
      "vars": ["t"],                        # 0 to 3 real variables
      "box": [["0", "1"]],                  # one [lo, hi] per variable (rationals, see below)
      "expr": "(t**(29/20) + 2)**(50/161) / log(1 + t)",
      "claims": [["<", "1.00724"]],         # list of [op, bound], op in < <= > >=
      "cells": [[["0","1/2"]], [["1/2","1"]]],   # optional cover of the box
      "max_depth": 30,                      # bisection depth cap when "cells" is absent
      "prec_bits": 64,                      # outward rounding precision of every node
      "exp_terms": 22                       # Taylor terms in exp/log point bounds
    }

Rationals are written as strings: integers ``"3"``, fractions ``"-7/50"``, decimals ``"0.25"``
(read exactly).  The expression grammar is a Python-syntax subset:

* numbers (exact decimals), the declared variables, ``+ - * /``, unary ``-``;
* ``e ** k``: ``k`` a constant rational; integer ``k >= 0`` gives a natural power (base interval
  must be ``>= 0``), non-integer ``k > 0`` gives ``Real.rpow`` (base ``>= 0``), ``k < 0`` is
  rewritten to ``1 / e ** (-k)``;
* ``log(e)``, ``exp(e)``, ``sqrt(e)``; ``log2(e) = log(e) / log(2)``;
  ``h(e) = -(e*log(e)) - (1-e)*log(1-e)`` (binary entropy in nats), ``h2(e) = h(e) / log(2)``.

Variable-free arithmetic subterms are folded to one exact rational.  The Lean definition
``<name>.F`` is the expression after this folding and macro expansion; to use a certificate
for a function defined elsewhere, prove ``yourFun t = <name>.F t`` (typically ``unfold``,
``ring_nf``/``norm_num``) and rewrite.  Divisors must have positive enclosures.

Method
------
Each cell is evaluated by the natural interval extension of the expression, node by node, with
every intermediate endpoint rounded outward to ``prec_bits`` significant bits.  The Python
evaluator mirrors the side conditions of the Lean lemmas exactly (`exp`/`log` bounds use the
same rational Taylor formulas `expLo`/`expHi` as the Lean library, and `x^(n/d)` uses
`lo^d <= a^n`), so every emitted `decide +kernel` goal is known to be true before Lean runs.
Without ``cells`` the box is bisected adaptively (widest relative side first) until every claim
holds on every cell; with ``cells`` the given cover must be a guillotine partition (it is
reassembled into a binary split tree; bisection outputs always are).

Output (per CERT, inside ``namespace <module-last-component>.<name>``)
-----------------------------------------------------------------------
* ``F`` (the folded expression) and ``Goal`` (conjunction of the claims, rational casts);
* ``leaf_i`` lemmas (one per cell) and ``cover : CoverN Goal box`` (or ``holds : Goal``
  for 0 variables);
* ``main``: the claims with real literals, e.g.
  ``∀ t : ℝ, 0 ≤ t → t ≤ 1 → F t < 25181 / 25000``.
A trailing ``run_cmd`` guard rejects any non-standard axiom in the ``main`` theorems.

Limitations: the natural interval extension suffers from the dependency problem, so wide
cells around a tight optimum need many leaves (kernel time grows linearly with the leaf count);
rewrite expressions in a dependency-free form where possible (as one would for mpmath/Arb).
Measured: a 12-node leaf with four rational powers costs about 0.3-0.6 s of build time, so a few
hundred cells per module is practical; a margin of ~1e-5 at a flat maximum can need thousands.
There is no mean-value/Taylor form (no derivative enclosures) yet.  Run ``--check`` first to see
the cell count.  Examples: ``scripts/interval_cert_examples/*.json`` and the modules
``lean/InfoTheory/PaperProofs/IntervalCertDemo*.lean`` built from them.
"""

from __future__ import annotations

import argparse
import ast
import json
import math
import sys
from decimal import Decimal, getcontext
from fractions import Fraction as Q

getcontext().prec = 60

# --------------------------------------------------------------------------------------------
# Rationals and Lean literals


def parse_q(s) -> Q:
    if isinstance(s, int):
        return Q(s)
    s = str(s).strip()
    return Q(s)  # Fraction accepts "3", "-7/50", "0.25", "1e-3" exactly


def lean_q(q: Q) -> str:
    """Canonical Lean ℚ literal (identical text for identical values)."""
    if q.denominator == 1:
        return f"({q.numerator} : ℚ)"
    return f"({q.numerator} / {q.denominator} : ℚ)"


def lean_r(q: Q) -> str:
    if q.denominator == 1:
        return f"({q.numerator} : ℝ)"
    return f"({q.numerator} / {q.denominator} : ℝ)"


def rd(x: Q, bits: int) -> Q:
    """Round down to `bits` significant bits (dyadic)."""
    if x == 0:
        return x
    e = abs(x.numerator).bit_length() - x.denominator.bit_length()
    s = bits - e
    if s >= 0:
        sc = 1 << s
        return Q(math.floor(x * sc), sc)
    sc = 1 << (-s)
    return Q(math.floor(x / sc) * sc)


def ru(x: Q, bits: int) -> Q:
    return -rd(-x, bits)


def dec(q: Q) -> Decimal:
    return Decimal(q.numerator) / Decimal(q.denominator)


def q_of_dec(d: Decimal) -> Q:
    return Q(d)


# --------------------------------------------------------------------------------------------
# Mirrors of the Lean rational functions (must match IntervalCertSupport.lean exactly)


def exp_poly(x: Q, n: int) -> Q:
    s, term = Q(0), Q(1)
    for i in range(n):
        if i > 0:
            term = term * x / i
        s += term
    return s


def exp_unit_hi(y: Q, n: int) -> Q:
    return exp_poly(y, n) + y ** n * (n + 1) / (math.factorial(n) * n)


def exp_hi(a: Q, n: int, k: int) -> Q:
    if a >= 0:
        return exp_unit_hi(a / k, n) ** k
    return 1 / exp_poly(-a, n)


def exp_lo(a: Q, n: int, k: int) -> Q:
    if a >= 0:
        return exp_poly(a, n)
    return 1 / exp_unit_hi(-a / k, n) ** k


def exp_ok(a: Q, n: int, k: int) -> bool:
    return n > 0 and k > 0 and abs(a) <= k


def choose_k(*xs: Q) -> int:
    m = max(abs(x) for x in xs)
    return max(1, math.ceil(2 * m))


# --------------------------------------------------------------------------------------------
# Expression AST: tuples
#   ('var', i) ('const', q) ('add'|'sub'|'mul'|'div', a, b) ('neg', a)
#   ('pow', a, n) ('rpow', a, n, d) ('log', a) ('exp', a) ('sqrt', a)


class CertError(Exception):
    pass


def parse_expr(src: str, names: list[str]):
    tree = ast.parse(src, mode="eval").body

    def const_of(node):
        e = conv(node)
        e = fold(e)
        if e[0] != "const":
            raise CertError(f"exponent must be a constant rational: {ast.unparse(node)}")
        return e[1]

    def conv(node):
        if isinstance(node, ast.Constant) and isinstance(node.value, (int, float)):
            # re-read the literal text exactly (floats are parsed from source text)
            return ("const", Q(ast.get_source_segment(src, node) or repr(node.value)))
        if isinstance(node, ast.Name):
            if node.id not in names:
                raise CertError(f"unknown variable {node.id}")
            return ("var", names.index(node.id))
        if isinstance(node, ast.UnaryOp) and isinstance(node.op, ast.USub):
            return ("neg", conv(node.operand))
        if isinstance(node, ast.UnaryOp) and isinstance(node.op, ast.UAdd):
            return conv(node.operand)
        if isinstance(node, ast.BinOp):
            ops = {ast.Add: "add", ast.Sub: "sub", ast.Mult: "mul", ast.Div: "div"}
            if type(node.op) in ops:
                return (ops[type(node.op)], conv(node.left), conv(node.right))
            if isinstance(node.op, ast.Pow):
                base = conv(node.left)
                k = const_of(node.right)
                if k < 0:
                    return ("div", ("const", Q(1)), mkpow(base, -k))
                return mkpow(base, k)
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and len(node.args) == 1:
            f, a = node.func.id, conv(node.args[0])
            if f in ("log", "exp", "sqrt"):
                return (f, a)
            if f == "log2":
                return ("div", ("log", a), ("log", ("const", Q(2))))
            if f in ("h", "h2"):
                one_minus = ("sub", ("const", Q(1)), a)
                hn = ("sub", ("neg", ("mul", a, ("log", a))), ("mul", one_minus, ("log", one_minus)))
                return hn if f == "h" else ("div", hn, ("log", ("const", Q(2))))
        raise CertError(f"unsupported syntax: {ast.unparse(node)}")

    def mkpow(base, k: Q):
        if k.denominator == 1:
            return ("pow", base, k.numerator)
        return ("rpow", base, k.numerator, k.denominator)

    return fold(conv(tree))


def fold(e):
    """Fold variable-free rational arithmetic into constants."""
    tag = e[0]
    if tag in ("var", "const"):
        return e
    if tag in ("add", "sub", "mul", "div"):
        a, b = fold(e[1]), fold(e[2])
        if a[0] == "const" and b[0] == "const":
            x, y = a[1], b[1]
            if tag == "add":
                return ("const", x + y)
            if tag == "sub":
                return ("const", x - y)
            if tag == "mul":
                return ("const", x * y)
            if y == 0:
                raise CertError("division by zero constant")
            return ("const", x / y)
        return (tag, a, b)
    if tag == "neg":
        a = fold(e[1])
        return ("const", -a[1]) if a[0] == "const" else ("neg", a)
    if tag == "pow":
        a = fold(e[1])
        return ("const", a[1] ** e[2]) if a[0] == "const" else ("pow", a, e[2])
    if tag == "rpow":
        return ("rpow", fold(e[1]), e[2], e[3])
    return (tag, fold(e[1]))


def lean_expr(e, names) -> str:
    tag = e[0]
    if tag == "var":
        return names[e[1]]
    if tag == "const":
        return lean_r(e[1])
    if tag in ("add", "sub", "mul", "div"):
        op = {"add": "+", "sub": "-", "mul": "*", "div": "/"}[tag]
        return f"({lean_expr(e[1], names)} {op} {lean_expr(e[2], names)})"
    if tag == "neg":
        return f"(-{lean_expr(e[1], names)})"
    if tag == "pow":
        return f"({lean_expr(e[1], names)} ^ {e[2]})"
    if tag == "rpow":
        return f"({lean_expr(e[1], names)} ^ (({e[2]} : ℝ) / {e[3]}))"
    fn = {"log": "Real.log", "exp": "Real.exp", "sqrt": "Real.sqrt"}[tag]
    return f"({fn} {lean_expr(e[1], names)})"


# --------------------------------------------------------------------------------------------
# Interval evaluation that records Lean steps


class Evaluator:
    def __init__(self, bits: int, terms: int):
        self.bits, self.terms = bits, terms
        self.default_bits, self.default_terms = bits, terms
        self.log_cache: dict = {}
        self.exp_cache: dict = {}
        self.rpow_cache: dict = {}
        self.consts: dict = {}   # rational -> name of a hoisted `Encl q q q` lemma
        self.expos: dict = {}    # (n, d) -> name of a hoisted exponent-cast lemma

    def const_name(self, q: Q) -> str:
        if q not in self.consts:
            self.consts[q] = f"const_{len(self.consts)}"
        return self.consts[q]

    def expo_name(self, n: int, d: int) -> str:
        if (n, d) not in self.expos:
            self.expos[(n, d)] = f"expo_{len(self.expos)}"
        return self.expos[(n, d)]

    def hoisted(self) -> str:
        out = []
        for q, nm in self.consts.items():
            out.append(f"theorem {nm} : Encl {lean_r(q)} {lean_q(q)} {lean_q(q)} :=\n"
                       f"  encl_const {lean_q(q)} (by norm_num)\n")
        for (n, d), nm in self.expos.items():
            out.append(f"theorem {nm} : (({n} : ℕ) : ℝ) / (({d} : ℕ) : ℝ) = ({n} : ℝ) / {d} := by norm_num\n")
        return "\n".join(out)

    # point bounds ---------------------------------------------------------------------------
    def log_lo(self, a: Q):
        """Rational lo and k with exp_ok(lo) and exp_hi(lo) <= a."""
        key = ("lo", a)
        if key in self.log_cache:
            return self.log_cache[key]
        L = q_of_dec(dec(a).ln())
        eps = max(abs(L), Q(1)) / (1 << self.bits)
        for _ in range(60):
            lo = rd(L - eps, self.bits + 8)
            k = choose_k(lo)
            if exp_hi(lo, self.terms, k) <= a:
                self.log_cache[key] = (lo, k)
                return lo, k
            eps *= 4
        raise CertError(f"log lower bound failed at {a}")

    def log_hi(self, b: Q):
        key = ("hi", b)
        if key in self.log_cache:
            return self.log_cache[key]
        L = q_of_dec(dec(b).ln())
        eps = max(abs(L), Q(1)) / (1 << self.bits)
        for _ in range(60):
            hi = ru(L + eps, self.bits + 8)
            k = choose_k(hi)
            if b <= exp_lo(hi, self.terms, k):
                self.log_cache[key] = (hi, k)
                return hi, k
            eps *= 4
        raise CertError(f"log upper bound failed at {b}")

    def rpow_lo(self, a: Q, n: int, d: int) -> Q:
        if a == 0:
            return Q(0)
        key = ("lo", a, n, d)
        if key not in self.rpow_cache:
            v = q_of_dec((dec(a).ln() * Decimal(n) / Decimal(d)).exp())
            eps = v / (1 << self.bits)
            for _ in range(60):
                lo = rd(v - eps, self.bits)
                if lo <= 0 or lo ** d <= a ** n:
                    break
                eps *= 4
            else:
                raise CertError("rpow lower bound failed")
            self.rpow_cache[key] = lo
        return self.rpow_cache[key]

    def rpow_hi(self, b: Q, n: int, d: int) -> Q:
        if b == 0:
            return Q(0)
        key = ("hi", b, n, d)
        if key not in self.rpow_cache:
            v = q_of_dec((dec(b).ln() * Decimal(n) / Decimal(d)).exp())
            eps = v / (1 << self.bits)
            for _ in range(60):
                hi = ru(v + eps, self.bits)
                if b ** n <= hi ** d:
                    break
                eps *= 4
            else:
                raise CertError("rpow upper bound failed")
            self.rpow_cache[key] = hi
        return self.rpow_cache[key]

    # node evaluation -------------------------------------------------------------------------
    def run(self, e, box, names):
        """Return (lo, hi, steps, final_name); steps are Lean `have` lines."""
        steps: list[str] = []
        counter = [0]
        bits = self.bits

        def fresh():
            counter[0] += 1
            return f"e{counter[0]}"

        var_names = {}
        for i, (a, b) in enumerate(box):
            nm = f"v{i}"
            steps.append(f"have {nm} : Encl {names[i]} {lean_q(a)} {lean_q(b)} := encl_of_le h{2*i} h{2*i+1}")
            var_names[i] = nm

        D = "(by decide +kernel)"

        def go(e):
            tag = e[0]
            if tag == "var":
                a, b = box[e[1]]
                return a, b, var_names[e[1]]
            if tag == "const":
                q = e[1]
                return q, q, self.const_name(q)
            if tag in ("add", "sub", "mul", "div"):
                a, b, x = go(e[1])
                c, d, y = go(e[2])
                if tag == "add":
                    lo, hi = rd(a + c, bits), ru(b + d, bits)
                    lem = "encl_add"
                elif tag == "sub":
                    lo, hi = rd(a - d, bits), ru(b - c, bits)
                    lem = "encl_sub"
                elif tag == "mul":
                    cs = [a * c, a * d, b * c, b * d]
                    lo, hi = rd(min(cs), bits), ru(max(cs), bits)
                    lem = "encl_mul"
                else:
                    if c <= 0:
                        raise CertError("divisor enclosure is not positive")
                    cs = [a / c, a / d, b / c, b / d]
                    lo, hi = rd(min(cs), bits), ru(max(cs), bits)
                    lem = "encl_div"
                nm = fresh()
                steps.append(f"have {nm} := {lem} {lean_q(lo)} {lean_q(hi)} {x} {y} {D}")
                return lo, hi, nm
            if tag == "neg":
                a, b, x = go(e[1])
                nm = fresh()
                steps.append(f"have {nm} := encl_neg {lean_q(-b)} {lean_q(-a)} {x} {D}")
                return -b, -a, nm
            if tag == "pow":
                a, b, x = go(e[1])
                n = e[2]
                if a < 0:
                    raise CertError("natural power of an interval with negative part")
                lo, hi = rd(a ** n, bits), ru(b ** n, bits)
                nm = fresh()
                steps.append(f"have {nm} := encl_pow {n} {lean_q(lo)} {lean_q(hi)} {x} {D}")
                return lo, hi, nm
            if tag == "rpow":
                a, b, x = go(e[1])
                n, d = e[2], e[3]
                if a < 0:
                    raise CertError("rpow of an interval with negative part")
                lo, hi = self.rpow_lo(a, n, d), self.rpow_hi(b, n, d)
                nm = fresh()
                steps.append(
                    f"have {nm} := encl_rpow (({n} : ℝ) / {d}) {n} {d} {self.expo_name(n, d)} "
                    f"{lean_q(lo)} {lean_q(hi)} {x} {D}")
                return lo, hi, nm
            if tag == "sqrt":
                a, b, x = go(e[1])
                if b < 0:
                    raise CertError("sqrt of a negative interval")
                if a <= 0:
                    lo = Q(0)
                else:
                    lo = rd(q_of_dec(dec(a).sqrt()) * (1 - Q(1, 1 << bits)), bits)
                    while lo * lo > a:
                        lo = rd(lo * (1 - Q(1, 1 << (bits // 2))), bits)
                hi = ru(q_of_dec(dec(b).sqrt()) * (1 + Q(1, 1 << bits)), bits)
                while hi * hi < b:
                    hi = ru(hi * (1 + Q(1, 1 << (bits // 2))), bits)
                nm = fresh()
                steps.append(f"have {nm} := encl_sqrt {lean_q(lo)} {lean_q(hi)} {x} {D}")
                return lo, hi, nm
            if tag == "exp":
                a, b, x = go(e[1])
                k = choose_k(a, b)
                lo = rd(exp_lo(a, self.terms, k), bits)
                hi = ru(exp_hi(b, self.terms, k), bits)
                nm = fresh()
                steps.append(f"have {nm} := encl_exp {self.terms} {k} {lean_q(lo)} {lean_q(hi)} {x} {D}")
                return lo, hi, nm
            if tag == "log":
                a, b, x = go(e[1])
                if a <= 0:
                    raise CertError("log of an interval that is not positive")
                lo, k1 = self.log_lo(a)
                hi, k2 = self.log_hi(b)
                k = max(k1, k2)
                # one k for both endpoints; re-verify with the common k
                if not (exp_ok(lo, self.terms, k) and exp_hi(lo, self.terms, k) <= a
                        and exp_ok(hi, self.terms, k) and b <= exp_lo(hi, self.terms, k)):
                    raise CertError("log bound failed with common reduction factor")
                nm = fresh()
                steps.append(f"have {nm} := encl_log {self.terms} {k} {lean_q(lo)} {lean_q(hi)} {x} {D}")
                return lo, hi, nm
            raise CertError(f"unknown node {tag}")

        lo, hi, nm = go(e)
        return lo, hi, steps, nm


# --------------------------------------------------------------------------------------------
# Claims, covers, emission

OPS = {"<": "lt_of_encl", "<=": "le_of_encl", ">": "gt_of_encl", ">=": "ge_of_encl"}


def claim_holds(op, c, lo, hi):
    return {"<": hi < c, "<=": hi <= c, ">": c < lo, ">=": c <= lo}[op]


def claim_lean(op, lhs, c_text):
    return {"<": f"{lhs} < {c_text}", "<=": f"{lhs} ≤ {c_text}",
            ">": f"{c_text} < {lhs}", ">=": f"{c_text} ≤ {lhs}"}[op]


def bisect(ev, e, box, names, claims, depth, max_depth, orig_widths):
    try:
        lo, hi, _, _ = ev.run(e, box, names)
    except CertError:
        lo, hi = None, None
    if lo is not None and all(claim_holds(op, c, lo, hi) for op, c in claims):
        return ("leaf", box)
    if depth >= max_depth or not box:
        raise CertError(f"no certificate on cell {[(str(a), str(b)) for a, b in box]} "
                        f"(enclosure {lo}, {hi})")
    j = max(range(len(box)), key=lambda i: (box[i][1] - box[i][0]) / orig_widths[i])
    a, b = box[j]
    m = (a + b) / 2
    left = list(box); left[j] = (a, m)
    right = list(box); right[j] = (m, b)
    return ("split", j, m,
            bisect(ev, e, left, names, claims, depth + 1, max_depth, orig_widths),
            bisect(ev, e, right, names, claims, depth + 1, max_depth, orig_widths))


def box_ok(box):
    return all(a <= b for a, b in box)


def tree_from_cells(box, cells):
    """Reassemble a guillotine partition into a split tree."""
    cells = [c for c in cells if all(max(ca, ba) < min(cb, bb) or (ca == cb == ba == bb)
                                     for (ca, cb), (ba, bb) in zip(c, box))]
    if len(cells) == 1 and [tuple(x) for x in cells[0]] == [tuple(x) for x in box]:
        return ("leaf", box)
    for j in range(len(box)):
        cuts = sorted({c[j][0] for c in cells} | {c[j][1] for c in cells})
        for m in cuts:
            if not (box[j][0] < m < box[j][1]):
                continue
            if all(c[j][1] <= m or c[j][0] >= m for c in cells):
                left = list(box); left[j] = (box[j][0], m)
                right = list(box); right[j] = (m, box[j][1])
                return ("split", j, m,
                        tree_from_cells(left, [c for c in cells if c[j][1] <= m]),
                        tree_from_cells(right, [c for c in cells if c[j][0] >= m]))
    raise CertError(f"cells do not form a guillotine partition of {box}")


def leaves(tree, out):
    if tree[0] == "leaf":
        out.append(tree[1])
    else:
        leaves(tree[3], out)
        leaves(tree[4], out)
    return out


def emit_cert(cert, ev):
    name = cert["name"]
    names = cert.get("vars", [])
    nv = len(names)
    if nv > 3:
        raise CertError("at most 3 variables are supported")
    box = [(parse_q(a), parse_q(b)) for a, b in cert.get("box", [])]
    if len(box) != nv:
        raise CertError("box dimension does not match vars")
    claims = [(op, parse_q(c)) for op, c in cert["claims"]]
    for op, _ in claims:
        if op not in OPS:
            raise CertError(f"bad claim operator {op}")
    e = parse_expr(cert["expr"], names)
    ev.bits = int(cert.get("prec_bits", ev.default_bits))
    ev.terms = int(cert.get("exp_terms", ev.default_terms))

    if nv == 0:
        tree = ("leaf", [])
    elif "cells" in cert:
        cells = [[(parse_q(a), parse_q(b)) for a, b in c] for c in cert["cells"]]
        tree = tree_from_cells(box, cells)
    else:
        widths = [b - a for a, b in box]
        tree = bisect(ev, e, box, names, claims, 0, int(cert.get("max_depth", 30)), widths)
    cells = leaves(tree, [])

    L = []
    binders = " ".join(f"({v} : ℝ)" for v in names)
    fexpr = lean_expr(e, names)
    L.append(f"namespace {name}\n")
    L.append(f"/-- The certified expression (after constant folding and macro expansion). -/")
    if nv:
        L.append(f"def F {binders} : ℝ :=\n  {fexpr}\n")
    else:
        L.append(f"def F : ℝ :=\n  {fexpr}\n")
    app = "F " + " ".join(names) if nv else "F"
    goal = " ∧ ".join(claim_lean(op, app, f"(({lean_q(c)}) : ℝ)") for op, c in claims)
    if nv:
        L.append(f"/-- The claims, with rational casts. -/\ndef Goal {binders} : Prop :=\n  {goal}\n")
    else:
        L.append(f"/-- The claims, with rational casts. -/\ndef Goal : Prop :=\n  {goal}\n")

    cover = {1: "Cover1", 2: "Cover2", 3: "Cover3"}.get(nv)
    lo_all, hi_all = None, None
    for i, cell in enumerate(cells):
        lo, hi, steps, nm = ev.run(e, cell, names)
        if not all(claim_holds(op, c, lo, hi) for op, c in claims):
            raise CertError(f"claim fails on given cell {cell}: [{float(lo)}, {float(hi)}]")
        lo_all = lo if lo_all is None else min(lo_all, lo)
        hi_all = hi if hi_all is None else max(hi_all, hi)
        concl = [f"{OPS[op]} {nm} (by decide +kernel)" for op, _ in claims]
        concl_term = concl[0] if len(concl) == 1 else "⟨" + ", ".join(concl) + "⟩"
        if nv:
            bounds = " ".join(f"{lean_q(a)} {lean_q(b)}" for a, b in cell)
            hyps = " ".join(f"h{j}" for j in range(2 * nv))
            L.append(f"theorem leaf_{i} : {cover} Goal {bounds} := by")
            L.append(f"  intro {' '.join(names)} {hyps}")
            # Cover binders order: all variables, then hypotheses pairwise
        else:
            L.append("theorem holds : Goal := by")
        for s in steps:
            L.append("  " + s)
        L.append(f"  exact {concl_term}\n")

    if nv:
        counter = [0]

        def term(t):
            if t[0] == "leaf":
                k = counter[0]
                counter[0] += 1
                return f"leaf_{k}"
            j, m = t[1], t[2]
            lem = f"{cover}.split" if nv == 1 else f"{cover}.split{j + 1}"
            lt = term(t[3])
            rt = term(t[4])
            return f"({lem} {lean_q(m)} {lt} {rt})"

        bounds = " ".join(f"{lean_q(a)} {lean_q(b)}" for a, b in box)
        L.append(f"theorem cover : {cover} Goal {bounds} :=\n  {term(tree)}\n")
        # user-facing statement with real literals
        quant = " ".join(names)
        hyp_txt = " → ".join(f"{lean_r(a)} ≤ {v} → {v} ≤ {lean_r(b)}" for v, (a, b) in zip(names, box))
        concl = " ∧ ".join(claim_lean(op, app, lean_r(c)) for op, c in claims)
        L.append(f"/-- Certified claim `{cert['expr']}` {', '.join(op + ' ' + str(c) for op, c in claims)} "
                 f"on the box. -/")
        L.append(f"theorem main : ∀ {quant} : ℝ, {hyp_txt} →\n    {concl} := by")
        hn = " ".join(f"h{j}" for j in range(2 * nv))
        L.append(f"  intro {quant} {hn}")
        args = " ".join(f"(by push_cast; linarith)" for _ in range(2 * nv))
        L.append(f"  have hg := cover {quant} {args}")
        L.append("  simp only [Goal] at hg")
        L.append("  push_cast at hg")
        L.append("  exact hg\n")
    else:
        concl = " ∧ ".join(claim_lean(op, "F", lean_r(c)) for op, c in claims)
        L.append(f"/-- Certified claim `{cert['expr']}` "
                 f"{', '.join(op + ' ' + str(c) for op, c in claims)}. -/")
        L.append(f"theorem main : {concl} := by")
        L.append("  have hg := holds")
        L.append("  simp only [Goal] at hg")
        L.append("  push_cast at hg")
        L.append("  exact hg\n")
    L.append(f"end {name}\n")
    info = {"name": name, "cells": len(cells), "lo": lo_all, "hi": hi_all}
    return "\n".join(L), info


def generate(spec) -> tuple[str, list]:
    module = spec["module"]
    ns = module
    parts = [
        "import InfoTheory.PaperProofs.IntervalCertSupport\n",
        "/-!",
        f"# {module.split('.')[-1]}: generated interval certificate",
        "",
        "Generated by `scripts/interval_cert_to_lean.py`; do not edit by hand.",
        "",
        spec.get("doc", "").strip(),
        "-/\n",
        "namespace " + ns + "\n",
        "open InfoTheory.PaperProofs.IntervalCert\n",
        "noncomputable section\n",
    ]
    infos, bodies = [], []
    ev = Evaluator(int(spec.get("prec_bits", 64)), int(spec.get("exp_terms", 22)))
    for cert in spec["certificates"]:
        text, info = emit_cert(cert, ev)
        bodies.append(text)
        infos.append(info)
    parts.append("/-! Hoisted constants and exponent casts. -/\n")
    parts.append(ev.hoisted())
    parts.extend(bodies)
    parts.append("end\n")
    parts.append(f"end {ns}\n")
    guard = ",\n      ".join(f"``{ns}.{c['name']}.main" for c in spec["certificates"])
    parts.append(
        "run_cmd do\n"
        f"  for result in [\n      {guard}] do\n"
        "    let axioms ← Lean.collectAxioms result\n"
        "    let extra := axioms.filter fun ax =>\n"
        "      !#[``propext, ``Classical.choice, ``Quot.sound].contains ax\n"
        "    unless extra.isEmpty do\n"
        "      throwError \"{result} depends on disallowed axioms: {extra}\"\n")
    return "\n".join(parts), infos


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("cert", help="JSON certificate")
    ap.add_argument("-o", "--output", help="output .lean path")
    ap.add_argument("--check", action="store_true", help="only search/verify, print summary")
    args = ap.parse_args(argv)
    with open(args.cert) as fh:
        spec = json.load(fh)
    try:
        text, infos = generate(spec)
    except CertError as err:
        print(f"certificate failed: {err}", file=sys.stderr)
        return 1
    for i in infos:
        print(f"{i['name']}: {i['cells']} cell(s), enclosure [{float(i['lo']):.12g}, "
              f"{float(i['hi']):.12g}]")
    if args.output and not args.check:
        with open(args.output, "w") as fh:
            fh.write(text)
        print(f"wrote {args.output}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
