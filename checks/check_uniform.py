#!/usr/bin/env python3
"""Exact check of the inequalities in the proof for all q >= 8 (Proposition 6.7)
and of the elementary inequalities of Lemmas 6.2 and 6.3.

Needs sympy. An inequality P(q) > 0 for q >= q0 is accepted when the polynomial
P(q0 + s) has nonnegative coefficients and a positive constant term.
"""
import sys
from sympy import Rational as R, symbols, together, fraction, Poly, simplify, sqrt, diff, expand

q, b, s, k, d = symbols('q beta s k delta')
results = []


def pos(name, expr, q0):
    """expr > 0 for all real q >= q0 (expr rational in q, denominator positive there)."""
    num, den = fraction(together(expr))
    ok = True
    for p in (num, den):
        c = Poly(expand(p.subs(q, q0 + s)), s).all_coeffs()
        if all(x <= 0 for x in c):
            c = [-x for x in c]
            sign = -1
        else:
            sign = 1
        ok = ok and all(x >= 0 for x in c) and c[-1] > 0
        num_sign = sign if p is num else num_sign * sign
    results.append((name, bool(ok and num_sign > 0)))


def same(name, a, c):
    results.append((name, simplify(a - c) == 0))


phi = lambda x: 2 * (x - q) * (x - 1)**2
m = lambda kk: q**2 - 2 * q + kk
W = 2 * q - 2

# Lemma 6.2
pos('phi(q+1/4) < q^2-2q, q >= 3', q**2 - 2 * q - phi(q + R(1, 4)), 3)
pos('phi(q+1) > q^2, q >= 3', phi(q + 1) - q**2, 3)
pos('phi(q+2/5) < q^2-2q, q >= 8', q**2 - 2 * q - phi(q + R(2, 5)), 8)
pos('phi(q+3/5) > q^2, q >= 8', phi(q + R(3, 5)) - q**2, 8)
# contiguity t_- >= 1/(2q-1), squared
same('contiguity, k=0', (2 * q**2 - 1)**2 - (2 * q - 1)**2 * (4 * q + 1), 4 * q**2 * (q**2 - 4 * q + 2))
same('contiguity, k=1', (2 * q**2 - 3)**2 - (2 * q - 1)**2 * (4 * q - 3), 4 * (q**2 * (q - 2)**2 - 4 * q + 3))
same('contiguity, k=2', (2 * q**2 - 5)**2 - (2 * q - 1)**2 * (4 * q - 7), 4 * ((q - 1)**4 - 4 * q + 7))
pos('q^2-4q+2 > 0, q >= 4', q**2 - 4 * q + 2, 4)
pos('q^2(q-2)^2-4q+3 > 0, q >= 4', q**2 * (q - 2)**2 - 4 * q + 3, 4)
pos('(q-1)^4-4q+7 > 0, q >= 3', (q - 1)**4 - 4 * q + 7, 3)
# Lemma 6.3
pos('(q-3/4)^2 > (q^2+2q-2)/2, q >= 5', (q - R(3, 4))**2 - (q**2 + 2 * q - 2) / 2, 5)
for kk, r, mm in ((0, R(10), 8), (1, R(21, 2), 9), (2, R(11), 10)):
    results.append(('q=4, k=%d: phi(1+sqrt(h-m/2)) < m' % kk, bool(2 * (sqrt(r) - 3) * r < mm)))
# Proposition 6.7: a good prefix has a good child
pos('margin: 2-11/(5q)+1/(2q) < W/(q-2/5), q >= 8', W / (q - R(2, 5)) - 2 + R(11, 5) / q - R(1, 2) / q, 8)
same('(q+3/5)(2-11/(5q)) = 2q-1-33/(25q)', (q + R(3, 5)) * (2 - R(11, 5) / q), 2 * q - 1 - R(33, 25) / q)
results.append(('16/(5q) <= 2/5 for q >= 8', R(16, 40) <= R(2, 5)))
# Proposition 6.7: the start
V = b * (2 * q - b) - m(k) * b / (b - 1)
half = q + R(1, 2)
same('V(q+1/2)', V.subs(b, half), q + 1 - k + R(1, 4) + (3 - 4 * k) / (4 * q - 2))
same("V'(q+1/2)", diff(V, b).subs(b, half), -(q + R(1, 4) - k) / (q - R(1, 2))**2)
same("V''", diff(V, b, 2), -2 - 2 * m(k) / (b - 1)**3)
pos('phi(q+1/2) > q^2-2q+2, q >= 8', phi(half) - q**2 + 2 * q - 2, 8)
pos('(q+1/4)/(10(q-1/2)^2) < 3/200, q >= 8', R(3, 200) - (q + R(1, 4)) / (10 * (q - R(1, 2))**2), 8)
pos('k=2: 1/4-5/(4q-2) > 1/q, q >= 10', R(1, 4) - 5 / (4 * q - 2) - 1 / q, 10)
results.append(('k=0: 1/4+3/30+3/200 < 1-11/40', R(1, 4) + R(1, 10) + R(3, 200) < 1 - R(11, 40)))
results.append(('k=1: 1/4-1/30 > 1/8', R(1, 4) - R(1, 30) > R(1, 8)))
pos('(q-1/2)^2 <= q^2-2, q >= 3', q**2 - 2 - (q - R(1, 2))**2, 3)
for Q in (8, 9):
    lo = R(1, 4) - R(5, 4 * Q - 2)
    hi = lo + R(3, 200)
    results.append(('q=%d, k=2: phi(q+11/25) < m' % Q, phi(q + R(11, 25)).subs(q, Q) < Q**2 - 2 * Q + 2))
    results.append(('q=%d, k=2: child N-1 is good' % Q,
                    1 + R(1, Q) <= (Q + R(11, 25)) * lo + R(11, 25)
                    and (Q + R(3, 5)) * hi + R(3, 5) <= 2 - R(11, 5 * Q)
                    and 0 < lo and 1 + hi <= (2 * Q - 2) / (Q - R(2, 5))))

for name, ok in results:
    print('%-52s %s' % (name, 'ok' if ok else 'FAILED'))
bad = [r for r in results if not r[1]]
print('%d checks, %d failed' % (len(results), len(bad)))
sys.exit(1 if bad else 0)
