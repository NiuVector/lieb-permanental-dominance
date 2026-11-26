"""Exact boundary checks for the affine and projective line matching sums.

Finite fields are represented by residues in F_p[t]/(f). Reduced affine
forms x -> a*x+b and nonaffine forms x -> b+a/(x-c) enumerate every
linear fractional transformation once. Independently compare the cycle
histograms with those from the split, nonsplit, and unipotent classes.
Run with Python 3; no third-party packages are needed.
"""
from collections import Counter
from fractions import Fraction
from math import gcd, prod


class FiniteField:
    def __init__(self, p, modulus):
        self.p = p
        self.degree = len(modulus) - 1
        self.q = p**self.degree
        self.modulus = modulus
        q = self.q

        def digits(x):
            a = []
            for _ in range(self.degree):
                x, r = divmod(x, p)
                a.append(r)
            return a

        def encode(a):
            return sum((v % p) * p**i for i, v in enumerate(a))

        def multiply(a, b):
            c = [0] * (2 * self.degree - 1)
            for i, u in enumerate(a):
                for j, v in enumerate(b):
                    c[i + j] += u * v
            for k in range(len(c) - 1, self.degree - 1, -1):
                for j in range(self.degree):
                    c[k - self.degree + j] -= c[k] * modulus[j]
            return encode(c[:self.degree])

        coeffs = [digits(x) for x in range(q)]
        self.add = [[encode([u+v for u,v in zip(a,b)]) for b in coeffs] for a in coeffs]
        self.sub = [[encode([u-v for u,v in zip(a,b)]) for b in coeffs] for a in coeffs]
        self.mul = [[multiply(a,b) for b in coeffs] for a in coeffs]
        self.inv = [None] + [self.mul[x].index(1) for x in range(1, q)]


def cycle_partition(perm):
    assert len(set(perm)) == len(perm)
    visited = bytearray(len(perm))
    lengths = []
    for v in range(len(perm)):
        if visited[v]:
            continue
        length = 0
        x = v
        while not visited[x]:
            visited[x] = 1
            length += 1
            x = perm[x]
        if length > 1:
            lengths.append(length)
    return tuple(sorted(lengths))


def enumerate_actions(F, include_projective):
    q = F.q
    affine = Counter()
    for a in range(1, q):
        for b in range(q):
            if a == 1 and b == 0:
                continue
            perm = [F.add[b][y] for y in F.mul[a]]
            affine[cycle_partition(perm)] += 1
    assert sum(affine.values()) == q*(q-1)-1
    if not include_projective:
        return affine, None

    projective = affine.copy()
    for c in range(q):
        for a in range(1, q):
            kernel = [q if x == c else F.mul[a][F.inv[F.sub[x][c]]] for x in range(q)]
            for b in range(q):
                perm = [q if t == q else F.add[b][t] for t in kernel] + [b]
                projective[cycle_partition(perm)] += 1
    assert sum(projective.values()) == q*(q*q-1)-1
    return affine, projective


def counts_from_orders(F, include_projective):
    q, p = F.q, F.p

    def totient(d):
        return sum(gcd(i,d)==1 for i in range(1, d+1))

    affine = Counter({(p,) * (q//p): q-1})
    for d in range(2,q):
        if (q-1)%d == 0:
            affine[(d,) * ((q-1)//d)] += q*totient(d)
    if not include_projective:
        return affine, None
    projective = Counter({(p,) * (q//p): q*q-1})
    for size, count in [(q-1, q*(q+1)//2), (q+1, q*(q-1)//2)]:
        for d in range(2, size+1):
            if size%d == 0:
                projective[(d,) * (size//d)] += count*totient(d)
    return affine, projective



def cycle_factor(length, variant):
    if variant == "matching":
        return 2**(length//2)
    if variant == "short":
        return 5 if length in (3,5) else 2**(length//2)
    if length == 3:
        return 5
    if length%2:
        return 3 * 2**((length-3)//2)
    return 2**(length//2)


def sums(counts):
    totals = []
    for variant in ("matching", "short", "all_odd"):
        total = Fraction(0)
        for lengths, n in counts.items():
            weight = prod(cycle_factor(length, variant) for length in lengths)
            total += Fraction(n, weight-1)
        totals.append(total)
    return totals


def check(q, p, modulus):
    F = FiniteField(p, modulus)
    assert F.q == q
    a, g = enumerate_actions(F, True)
    assert (a,g) == counts_from_orders(F, True)
    for group, counts in [("AGL",a), ("PGL",g)]:
        ordinary, enhanced, all_odd = sums(counts)
        print(group, q, ordinary, enhanced, all_odd,
              f"{float(ordinary):.9f}", f"{float(enhanced):.9f}", f"{float(all_odd):.9f}", flush=True)
        if q >= (23 if group == "AGL" else 37):
            assert ordinary < 1
        if q >= (19 if group == "AGL" else 31):
            assert enhanced < 1 and all_odd < 1
        if q == (17 if group == "AGL" else 29):
            assert enhanced > 1 and all_odd > 1


def dihedral(n):
    counts = Counter()
    for a in (1,-1):
        for b in range(n):
            if a == 1 and b == 0:
                continue
            perm = [(a*x+b)%n for x in range(n)]
            counts[cycle_partition(perm)] += 1
    theoretical = Counter()
    for b in range(1,n):
        g = gcd(n,b)
        theoretical[(n//g,)*g] += 1
    for b in range(n):
        fixed = 1 if n%2 else (2 if b%2==0 else 0)
        theoretical[(2,)*((n-fixed)//2)] += 1
    assert counts == theoretical
    ordinary, enhanced, all_odd = sums(counts)
    print("D", n, ordinary, enhanced, all_odd, f"{float(ordinary):.9f}", f"{float(enhanced):.9f}", f"{float(all_odd):.9f}")
    if n >= 10:
        assert ordinary < 1 and enhanced < 1
    if n == 9:
        assert enhanced == Fraction(63,62) and all_odd < 1
    if n == 8:
        assert all_odd > 1


if __name__ == "__main__":
    print("group q-or-degree ordinary_exact short_exact all_odd_exact ordinary_decimal short_decimal all_odd_decimal")
    for n in range(3,14):
        dihedral(n)
    fields = {p:(p,[0,1]) for p in (2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53)}
    fields.update({
        4:(2,[1,1,1]), 8:(2,[1,1,0,1]), 9:(3,[1,0,1]), 16:(2,[1,1,0,0,1]),
        25:(5,[2,0,1]), 27:(3,[1,2,0,1]), 32:(2,[1,0,1,0,0,1]), 49:(7,[1,0,1])
    })
    for q, (p, modulus) in sorted(fields.items()):
        check(q, p, modulus)

