#!/usr/bin/env python3
"""Exact check of Proposition 6.8 (Table 1): explicit live witnesses for 3 <= q <= 7.

Integers and Fractions only. For each row, with g(z) = z^d p(1/z):
  1. the coefficients of g^2/(1 - z^r) are 1, -2q and the printed digits, periodic
     with period r after the printed preperiod;
  2. the digits lie in [m, h] = [h - 2q + 2, h] at each listed height;
  3. p(q) < 0 < p(q+1), and p(17/5) < 0 for q = 3; the zero beta of p in (q, q+1) is
     enclosed in an interval of width 10^-12, which agrees with the printed value;
  4. (beta - q + 1)(beta - 1)^2 > h;
  5. at each height one digit of the period gives infinitely many live levels:
     ascending (digit < h, tail sum >= 1) or descending with margin 1/10
     (digit > m, tail sum <= L - 1 - 1/10, L = (2q - 2)/(beta - 1)).
"""
from fractions import Fraction as Fr
import sys

ROWS = [  # q, heights, p (highest degree first), r, preperiod a_2.., period, printed beta
    (3, [7], [1, -3, -1, -1, -1, -1, 1], 5, [7, 4, 5, 7, 5, 5], [5, 5, 6, 3, 6], '3.40974'),
    (3, [8], [1, -3, -2, 1], 2, [6, 8, 4], [4, 5], '3.49086'),
    (4, [14, 15, 16], [1, -4, -2, -2, 1], 3, [12, 13, 14, 12], [13, 10, 13], '4.52842'),
    (5, [23, 24], [1, -5, -3, 1], 2, [20, 22, 19], [16, 20], '5.51140'),
    (6, [34, 35, 36], [1, -6, -3, 1, -1], 2, [31, 26, 26, 32, 33], [30, 34], '6.44513'),
    (7, [47, 48], [1, -7, -4, 1], 2, [42, 44, 44], [36, 45], '7.51459'),
    (7, [49], [1, -7, -3, -3, 1, 0, -1, 1], 3, [43, 37, 39, 47, 38, 49, 40, 38, 41, 42], [39, 39, 43], '7.45408'),
]


def p_at(p, x):
    v = Fr(0)
    for c in p:
        v = v * x + c
    return v


def main():
    bad = count = 0

    def ok(name, cond):
        nonlocal bad, count
        count += 1
        bad += not cond
        print('%-58s %s' % (name, 'ok' if cond else 'FAILED'))

    seen = set()
    for q, heights, p, r, pre, per, shown in ROWS:
        d = len(p) - 1
        c = [0] * (2 * d + 1)
        for i, a in enumerate(p):
            for j, b in enumerate(p):
                c[i + j] += a * b
        n = 2 + len(pre) + 6 * r
        n = max(n, 2 * d + 1 + 2 * r)
        a = []
        for j in range(n):
            a.append((c[j] if j < len(c) else 0) + (a[j - r] if j >= r else 0))
        want = [1, -2 * q] + pre + per * (n // r + 1)
        ok('q=%d %s: digits of g^2/(1-z^%d)' % (q, heights, r), a == want[:n] and n >= 2 * d + 1 + r)
        ok('q=%d %s: p(q) < 0 < p(q+1)' % (q, heights), p_at(p, Fr(q)) < 0 < p_at(p, Fr(q + 1)))
        if q == 3:
            ok('q=3 %s: p(17/5) < 0' % heights, p_at(p, Fr(17, 5)) < 0)
        lo, hi = Fr(q), Fr(q + 1)
        while hi - lo > Fr(1, 10**12):
            mid = (lo + hi) / 2
            lo, hi = (mid, hi) if p_at(p, mid) < 0 else (lo, mid)
        ok('q=%d %s: beta = %s' % (q, heights, shown), abs(lo - Fr(shown)) <= Fr(1, 200000) and abs(hi - Fr(shown)) <= Fr(1, 200000))
        for h in heights:
            m, W = h - 2 * q + 2, 2 * q - 2
            ok('h=%d: digits in [%d, %d]' % (h, m, h), all(m <= x <= h for x in pre + per))
            ok('h=%d: anchor condition' % h, (lo - q + 1) * (lo - 1)**2 > h)
            Llo = W / (hi - 1)
            found = []
            for i in range(r):
                # tail sum after the digit per[i]: offsets per[i+1..i+r] repeated, over (1 - t^r)
                off = [per[(i + 1 + e) % r] - m for e in range(r)]
                def tail(t):
                    return sum(g * t**(e + 1) for e, g in enumerate(off)) / (1 - t**r)
                smin, smax = tail(1 / hi), tail(1 / lo)
                if per[i] <= h - 1 and smin >= 1 and h >= 9:
                    found.append('ascending after %d' % per[i])
                if per[i] >= m + 1 and smax <= Llo - 1 - Fr(1, 10):
                    found.append('descending after %d' % per[i])
            ok('h=%d: live levels (%s)' % (h, ', '.join(found)), bool(found))
            seen.add(h)
    ok('heights with 3 <= q <= 7 other than 9 and 25',
       seen == {q * q - j for q in range(3, 8) for j in (0, 1, 2)} - {9, 25})
    print('%d checks, %d failed' % (count, bad))
    return 1 if bad else 0


if __name__ == '__main__':
    sys.exit(main())
