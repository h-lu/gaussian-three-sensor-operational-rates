#!/usr/bin/env python3
"""Finite arithmetic regressions for Sections 6 to 10.

These checks use neither floating point nor numerical entropy fitting.
All counts are for the explicitly generated finite objects only.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import product, permutations
from math import comb, gcd
from random import Random

stats = Counter()


def det(matrix):
    n = len(matrix)
    if not n:
        return 1
    return sum((-1)**j * x * det([row[:j] + row[j+1:] for row in matrix[1:]])
               for j, x in enumerate(matrix[0]))


def radix(P, Q):
    """Check a positive-radix design at all possible single-digit differences."""
    k = (P + 1)//2
    ell = [2, k, P + 1 - k]
    weights = [P, Q, P-Q]
    while True:
        base = 1 + sum(a*(b-1) for a, b in zip(weights, ell))
        if ell[0]*ell[1]*ell[2] > base:
            break
        ell[0] += 1
    assert max(ell) < base
    for a, b, c in product(*(range(1-v, v) for v in ell)):
        s = P*a + Q*b - (P-Q)*c
        assert abs(s) < base
        if s % base == 0:
            assert a == c == -b and P*a + F(P, Q)*Q*b == 0
        stats["radix differences"] += 1
    stats["strict radix designs"] += 1


def dyadic_tree(n, c, values):
    """Expand the entropy recursion using explicit disjoint raw coordinates.

    A group has a sign and a translation determined by earlier side sums.
    At a merge the new right groups change sign, and their translations
    acquire the signed total of the two halves. Check all terminal shifts.
    """
    cj, cl = c
    t = (max(abs(cj), abs(cl))-1).bit_length()
    assert t <= n
    total = 2**n
    paths = Counter()
    p = q = F(0)

    def visit(level, data):
        nonlocal p, q
        paths[level] += 1
        size = total//len(data)
        for w, groups in data:
            assert len(groups) == 2**level
            used = set()
            for sign, indices, offset in groups:
                assert len(indices)*2**level == size
                assert used.isdisjoint(indices)
                used.update(indices)
                assert sum(values[i] for i in indices) == sign*w + offset
            assert len(used) == size
        if level == t:
            p += F(abs(cj)+abs(cl), 2**t)
            w, groups = data[0]
            shifts = []
            for target in (cl, -cj):
                positive = negative = offset = 0
                count = 0
                for sign, indices, shift in groups[:abs(target)]:
                    x = sum(values[i] for i in indices)
                    if sign*target > 0:
                        positive += x
                        offset += shift
                    else:
                        negative += x
                        offset -= shift
                    count += len(indices)
                assert count*2**t == abs(target)*size
                assert positive-negative-offset == target*w
                shifts.append((positive, negative, offset))
            (E, f, a), (G, h, b) = shifts
            assert cj*(E-f-a)+cl*(G-h-b) == 0
            # H', Y1-E, Y1-F' as linear functions of Y1,Y2,W.
            e = sum(1 for sign, _, _ in groups[:abs(cl)] if sign*cl > 0)
            f0 = abs(cl)-e
            g = sum(1 for sign, _, _ in groups[:abs(cj)] if sign*cj < 0)
            sign_l = 1 if cl > 0 else -1
            sign_j = 1 if cj > 0 else -1
            alpha = sign_l*e
            beta = -sign_l*f0
            gamma = -sign_j*g
            A = [[cj, cl, -cj*alpha-cl*gamma], [1, 0, -alpha], [1, 0, -beta]]
            assert abs(det(A)) == cl*cl
            stats["terminal shifts and determinants"] += 1
            return

        p += F(1, 2**level)
        q += F(1, total)
        step = 2
        while step <= len(data):
            out = []
            for start in range(0, len(data), step):
                block = data[start:start+step]
                w = sum(x for x, _ in block[:step//2])
                s = sum(x for x, _ in block)
                merged = []
                for side in (0, 1):
                    half = block[side*(step//2):(side+1)*(step//2)]
                    for group in range(2**level):
                        copies = [g[group] for _, g in half]
                        sign = copies[0][0]
                        assert all(sg == sign for sg, _, _ in copies)
                        indices = sum((idx for _, idx, _ in copies), ())
                        shift = sum(x for _, _, x in copies)
                        merged.append((sign if not side else -sign, indices,
                                       shift + (sign*s if side else 0)))
                out.append((w, merged))
            visit(level+1, out)
            step *= 2

    visit(0, [(x, [(1, (i,), 0)]) for i, x in enumerate(values)])
    assert paths == Counter({v: comb(n, v) for v in range(t+1)})
    assert p == sum(F(comb(n, v), 2**v) for v in range(t)) + F(
        (abs(cj)+abs(cl))*comb(n, t), 2**t)
    assert q == F(sum(comb(n, v) for v in range(t)), total) < 1
    if not t:
        assert p == 2 and q == 0
    stats["dyadic recursions"] += 1


def matching(p, q, support, coupling, f1, f2):
    """Verify exact primal-dual equality by conditional matching masses.

    Equality of the conditional pair probabilities to the dual products
    on every used label eliminates all logarithms in the certificate.
    """
    A = tuple(support)
    labels = Counter()
    actual = Counter()
    for x, y in product(A, repeat=2):
        z = q*x-p*y
        labels[z] += f1[x]*f2[y]
        actual[z] += coupling.get((x, y), 0)
        stats["matching entries"] += 1
    assert max(labels.values()) <= 1
    assert sum(support.values()) == sum(coupling.values()) == 1
    for x in A:
        assert 0 < f1[x] <= 1 and 0 < f2[x] <= 1
        assert sum(coupling.get((x, y), 0) for y in A) == support[x]
        assert sum(coupling.get((y, x), 0) for y in A) == support[x]
        for y in A:
            z = q*x-p*y
            assert coupling.get((x, y), 0) == actual[z]*f1[x]*f2[y]
    stats["exact primal-dual matches"] += 1


def posterior(p, q, rng):
    """Check directed labels and the two different ways to quantize them."""
    lam = F(p, q)
    for t in (0, 1, 4, 7):
        for _ in range(20):
            x, xp, y = [F(rng.randrange(-100, 101), 13) for _ in range(3)]
            i, j = int((x*2**t)//1), int((xp*2**t)//1)
            c = xp+y
            delta = x+lam*y-lam*c
            assert delta == x-lam*xp
            exact = q*i-p*j
            label = exact//q
            assert abs(2**t*delta-F(exact, q)) < 1+abs(lam)
            assert abs(2**t*delta-label) < 2+abs(lam)
            assert (xp+lam*y-c)/(lam-1) == y
            if abs(2**t*delta-F(q*j-p*i, q)) >= 1+abs(lam):
                stats["directed labels that reject the reversal"] += 1
            stats["directed grid tests"] += 1
    if p == -q:
        weights = {0: F(1), 1: F(1, 2)}
        matching(-1, 1, {0: F(2, 3), 1: F(1, 3)},
                 {(0, 0): F(1, 3), (0, 1): F(1, 3), (1, 0): F(1, 3)},
                 weights, weights)
        law = {j: F(1, 5) for j in range(-2, 3)}
        matching(-1, 1, law, {(j, -j): v for j, v in law.items()}, law,
                 {j: F(1) for j in law})
    else:
        # x=pa+qb, y=qa+pb. Each used label has two pairs.
        law = {p*a+q*b: F(1, 4) for a, b in product(range(2), repeat=2)}
        assert len(law) == 4
        plan = {(p*a+q*b, q*a+p*b): F(1, 4) for a, b in product(range(2), repeat=2)}
        matching(p, q, law, plan, {j: F(1, 2) for j in law}, {j: F(1) for j in law})


def bit_patterns(p, q):
    """Group the eight bit triples by sum and by the requested value."""
    c = (-p, q, p-q)
    counts = Counter()
    by_sum = {}
    for bits in product(range(2), repeat=3):
        b1, b2, b3 = bits
        s = sum(a*b for a, b in zip(c, bits))
        assert s == -p*b1+q*b2-(q-p)*b3
        counts[s] += 1
        by_sum.setdefault(s, set()).add(p*q*(b2-b1))
    assert counts == Counter([0, 0]+list(c)+[-x for x in c])
    assert by_sum[0] == {0}
    harmonic = F(p, q) in (F(-1), F(1, 2), F(2))
    assert (len(set(map(abs, c))) < 3) == harmonic
    if harmonic:
        assert sorted(map(abs, c)) == [1, 1, 2]
        if p == -q:
            assert by_sum[-1] == by_sum[1] == {-1, 1}
            assert all(len(by_sum[s]) == 1 for s in (0, -2, 2))
    else:
        assert all(len(v) == 1 for v in by_sum.values())
    stats["rare-bit alphabets"] += 1


def pack(p, q, r, h, rng):
    """Recover every signed coarse target by residues and coprimality."""
    d = abs(p)+q+2
    m = rng.randrange(1, 5)*d+1
    assert gcd(d, m) == 1
    s = r-h
    x = [F(rng.randrange(-5*m, 5*m+1), m+1) for _ in range(r)]
    y = [F(rng.randrange(-4*m, 4*m+1), m+2) for _ in range(r)]
    a = (x, y, [x[i]+y[i] for i in range(r)])

    def floors(w, j):
        return [(m**j * z)//1 for z in w]

    def digits(w, j):
        return [right-m*left for right, left in zip(floors(w, j), floors(w, j-1))]

    def combine(x0, y0):
        return [q*i+p*j for i, j in zip(x0, y0)]

    coarse = combine(floors(x, 0), floors(y, 0))
    previous = None
    for j in range(s+1):
        A, B, C = [floors(w, j) for w in a]
        carry = [(z%d-u%d-v%d)%d for u, v, z in zip(A, B, C)]
        assert carry == [z-u-v for u, v, z in zip(A, B, C)]
        assert set(carry) <= {0, 1}
        if j:
            actual = [digits(w, j) for w in a]
            packed = [sum(m**(r-i-1)*z for i, z in enumerate(dig)) for dig in actual]
            shifted = packed[2]-packed[0]-packed[1]
            assert shifted == sum(m**(r-i-1)*(carry[i]-m*previous[i]) for i in range(r))
            target = q*packed[0]+p*packed[1]
            residues = combine(*[[z % d for z in v] for v in actual[:2]])
            lo, hi = min(0, p)*(m-1), (q+max(0, p))*(m-1)
            recovered = [0]*r
            for i in reversed(range(r)):
                candidates = [v for v in range(lo+(target-lo)%m, hi+1, m)
                              if (v-residues[i])%d == 0]
                assert len(candidates) == 1
                recovered[i] = candidates[0]
                target = (target-recovered[i])//m
            assert target == 0 and recovered == combine(*actual[:2])
            coarse = [m*u+v for u, v in zip(coarse, recovered)]
            stats["transposed digit strings"] += 1
        previous = carry
    assert coarse == combine(floors(x, s), floors(y, s))
    fine = [[m**s*t-k for t, k in zip(w, floors(w, s))] for w in a]
    assert [u+v-z for u, v, z in zip(*fine)] == previous
    assert [u+v for u, v in zip(coarse, combine(*fine[:2]))] == [
        (m**s)*t for t in combine(x, y)]
    stats["packed targets including zero coarse depth"] += 1


def crossing(rng):
    # Enumerate all tournaments for the induction step l=3, on four vertices.
    for mask in range(64):
        orientation = set()
        k = 0
        for i in range(4):
            for j in range(i+1, 4):
                orientation.add((i, j) if (mask >> k)&1 else (j, i))
                k += 1
        assert any((a,b) in orientation and (b,c) in orientation and (a,c) in orientation
                   for a,b,c in permutations(range(4), 3))
        stats["tournaments on four vertices"] += 1

    # Exact exponent margins for the threshold 2m-j<=8 in a finite range.
    for m in range(1, 9):
        for j in range(m+1):
            if 2*m-j > 8:
                continue
            for private in range(13):
                c0 = private+j
                theta = F(55, 9)
                eta = F(1, 1000*(5+c0))
                assert 14*(2-4*eta) > F(9, 2)*theta+21*eta
                assert 2*m-j-2+(c0+5)*eta < theta
                stats["rank-eight scale comparisons"] += 1
    for size in range(5, 12):
        for _ in range(10):
            pairs = list(product(range(size), repeat=2))
            rng.shuffle(pairs)
            number = len(pairs)//5
            edges = set()
            for k in range(number):
                group = pairs[5*k:5*k+5]
                edges.update((group[i][0], group[j][1]) for i in range(5)
                             for j in range(i+1, 5))
            P = size**2
            assert F(P, len(edges))**28 <= P**9 * F(P, number)**42
            stats["five-list instances"] += 1


def main():
    rng = Random(12292026)
    # (G, G#, S#+V) to (G, S#-R, S#-R#)
    assert abs(det([[1, 0, 0], [-1, 0, 1], [0, -1, 1]])) == 1
    for P in range(3, 16):
        for Q in range(1, P):
            if gcd(P, Q) == 1:
                radix(P, Q)
    for p, q in product(range(-6, 7), range(1, 7)):
        if p in (0, q) or gcd(p, q) != 1:
            continue
        bit_patterns(p, q)
        posterior(p, q, rng)
        for r in range(1, 7):
            for h in range(1, r+1):
                pack(p, q, r, h, rng)
        for _, cj, cl in permutations((-p, q, p-q)):
            t = (max(abs(cj), abs(cl))-1).bit_length()
            for n in (t, t+1, t+2):
                dyadic_tree(n, (cj, cl), [rng.randrange(-9, 10) for _ in range(2**n)])
    crossing(rng)
    assert stats["directed labels that reject the reversal"] > 100
    for key, n in sorted(stats.items()):
        print(f"PASS {key} = {n}")
    print("Exact finite test instances only. No asymptotic or universal inference from counts.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without Python -O")
    main()

