#!/usr/bin/env python3
"""Exact check of the two branching tables (heights 9 and 25).

Proposition 6.9 of the paper and Proposition S4.10 of its supplement. Only the
Python standard library is used; every number is a Fraction and every
comparison is exact. The program accepts or rejects the data below; it does
not search for anything.

Notation. q >= 3, k = 2, h = q^2, m = q^2 - 2q + 2, W = 2q - 2. A prefix is
(1, -2q, a_2, ..., a_{n-1}) with m <= a_j <= h; f is its completion with all
later digits m, and U(b) = -b^{n-1} f(1/b). An offset g stands for the digit
m + g, and U_{sigma g}(b) = b U_sigma(b) - g.

What is checked for each height:
  1. the prefix pi has digits in [m, h];
  2. U_pi(b1) < 0 and U_pi(b2) < 0, and b0 U_pi(b0) > x_lo at a point b0 of
     (b1, b2); as f_pi is strictly convex on (0, 1), U_pi < 0 outside (b1, b2);
  3. x_pi < x_hi: the convex function f_pi + x_hi z^n is positive on (0, 1),
     by a tangent argument between two rational points;
  4. N + eps <= x_lo and x_hi <= N + lam for an integer 1 <= N <= W;
  5. lam + margin <= W/(b2 - 1) - 1 and margin <= eps;
  6. the closed intervals of the table cover [b1 eps, b2 lam];
  7. for each row, the bounds of Lemma 6.5, propagated along the row, stay in
     the range where that lemma applies and end in [N' + eps, N' + lam];
  8. (b1 - q + 1)(b1 - 1)^2 > h, the anchor condition of Lemma 6.3.
"""
from fractions import Fraction as Fr
import sys

DATA = [
    dict(h=9, q=3, digits=[6, 7, 7, 5, 7, 6, 7, 5, 5],
         b1='3.5236', b2='3.5303', eps='0.002', lam='0.58', margin='0.0005',
         b0='3.527', xlo='1.29', xhi='1.30', z1='0.283527', z2='0.2835271',
         rows=[('0', '0.048', 'B', [], 3), ('0.048', '0.18', 'B', [3], 2),
               ('0.18', '0.206', 'A', [0, 0], 2), ('0.206', '0.2425', 'B', [3, 2], 2),
               ('0.2425', '0.286', 'A', [0, 0], 3), ('0.286', '0.446', 'A', [0], 1),
               ('0.446', '0.48', 'A', [0, 1], 2), ('0.48', '1.03', 'B', [], 4),
               ('1.03', '1.57', 'A', [], 1), ('1.57', '1.73', 'A', [1], 2),
               ('1.73', '1.773', 'A', [1, 2], 2), ('1.773', '1.8096', 'B', [4, 4], 2),
               ('1.8096', '1.853', 'A', [1, 2], 3), ('1.853', '2.01', 'A', [1], 3),
               ('2.01', '2.0476', 'A', [], 2)]),
    dict(h=25, q=5, digits=[20, 22, 18, 22, 17, 18, 18],
         b1='5.5102', b2='5.5171', eps='0.002', lam='0.77', margin='0.0005',
         b0='5.5137', xlo='2.17', xhi='2.18', z1='0.1813679', z2='0.181368',
         rows=[('0', '0.23', 'B', [], 5), ('0.23', '0.347', 'B', [5], 4),
               ('0.347', '0.367', 'A', [0, 1], 5), ('0.367', '0.5', 'A', [0], 2),
               ('0.5', '1.1', 'B', [], 6), ('1.1', '1.6', 'A', [], 1),
               ('1.6', '2.1', 'B', [], 7), ('2.1', '2.6', 'A', [], 2),
               ('2.6', '3.1', 'B', [], 8), ('3.1', '3.765', 'A', [], 3),
               ('3.765', '3.891', 'B', [8], 7), ('3.891', '3.912', 'A', [3, 4], 5),
               ('3.912', '4.03', 'A', [3], 5), ('4.03', '4.2482', 'A', [], 4)]),
]


def poly_tail(coeffs, c, n, z):
    """Value and derivative at z of sum coeffs[j] z^j + c z^n/(1-z), n = len(coeffs)."""
    val = sum(a * z**j for j, a in enumerate(coeffs)) + c * z**n / (1 - z)
    der = sum(j * a * z**(j - 1) for j, a in enumerate(coeffs) if j) \
        + c * (n * z**(n - 1) / (1 - z) + z**n / (1 - z)**2)
    return val, der


def check(d, out):
    q, h = d['q'], d['h']
    k, m, W = h - q * q + 2, h - 2 * q + 2, 2 * q - 2
    b1, b2, eps, lam, margin, b0, xlo, xhi, z1, z2 = (
        Fr(d[s]) for s in ('b1', 'b2', 'eps', 'lam', 'margin', 'b0', 'xlo', 'xhi', 'z1', 'z2'))
    pi = [1, -2 * q] + d['digits']
    n = len(pi)
    ok = lambda name, cond: out.append((h, name, bool(cond)))
    ok('k = 2 and q >= 3', k == 2 and q >= 3)
    ok('1 digits of the prefix in [m, h]', all(m <= a <= h for a in d['digits']))

    def U(b):
        return -b**(n - 1) * poly_tail(pi, m, n, 1 / b)[0]

    ok('2 U(b1) < 0', U(b1) < 0)
    ok('2 U(b2) < 0', U(b2) < 0)
    ok('2 b1 < b0 < b2 and b0 U(b0) > x_lo > 0', b1 < b0 < b2 and b0 * U(b0) > xlo > 0)

    def G(z):
        v, dv = poly_tail(pi, m, n, z)
        return v + xhi * z**n, dv + n * xhi * z**(n - 1)

    (g1, d1), (g2, d2) = G(z1), G(z2)
    ok('3 f + x_hi z^n > 0 on (0,1)',
       0 < z1 < z2 < 1 and d1 <= 0 <= d2 and g1 > 0 and g2 > 0 and g1 + d1 * (z2 - z1) > 0)
    N = int(xlo // 1)
    ok('4 x_pi in [N + eps, N + lam]', 1 <= N <= W and N + eps <= xlo and xhi <= N + lam)
    ok('5 margins', lam + margin <= W / (b2 - 1) - 1 and margin <= eps)
    left = Fr(0)
    cover = True
    for row in d['rows']:
        u, v = Fr(row[0]), Fr(row[1])
        cover &= (u <= left and v > left)
        left = v
    ok('6 the rows cover [b1 eps, b2 lam]', cover and left >= b2 * lam)
    lim = W / (b2 - 1)
    for i, (u, v, child, word, last) in enumerate(d['rows'], 1):
        lo, hi = max(Fr(u), b1 * eps), min(Fr(v), b2 * lam)
        good = lo <= hi
        if child == 'B':
            lo, hi = lo + b1, hi + b2
        for g in word:
            good &= 0 <= g <= W and lo - g > 0 and hi - g <= lim
            lo, hi = b1 * (lo - g), b2 * (hi - g)
        good &= 1 <= last <= W and last + eps <= lo and hi <= last + lam
        ok('7 row %d' % i, good)
    ok('8 anchor condition', (b1 - q + 1) * (b1 - 1)**2 > h)


def main():
    out = []
    for d in DATA:
        check(d, out)
    for h, name, good in out:
        print('h = %2d  %-45s %s' % (h, name, 'ok' if good else 'FAILED'))
    bad = [r for r in out if not r[2]]
    print('%d checks, %d failed' % (len(out), len(bad)))
    return 1 if bad else 0


if __name__ == '__main__':
    sys.exit(main())
