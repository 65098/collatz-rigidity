"""Explore NetGraph.opt with exact residue probabilities and integer rounding.
This independent numerical check does not evaluate NetGoal.U or prove a density bound.
"""
from array import array
from fractions import Fraction
from functools import cache
from sys import argv

UNIT = 10**20


@cache
def rho(s):
    """Solve SyracuseBalance.balance on each doubling cycle, storing 3^s P_s."""
    if s == 0:
        return [Fraction(1)]
    q = 3**s
    rhs = [Fraction(0)] * q
    for y, w in enumerate(rho(s-1)):
        rhs[((3*y+1) * pow(2, -1, q)) % q] = 3*w
    out = [None] * q
    for x in range(q):
        if out[x] is not None:
            continue
        cycle = []
        z = x
        acc = Fraction(0)
        while not cycle or z != x:
            cycle.append(z)
            acc = 2*acc + rhs[z]
            z = 2*z % q
        w = acc / (2**len(cycle)-1)
        for z in cycle:
            out[z] = w
            w = 2*w - rhs[z]
        assert w == out[x]
    assert sum(out) == q and min(out) >= 0
    return out


def mass(x):
    if not x:
        return Fraction(0)
    r = rho((x.bit_length()-1)//4+2)
    return r[x % len(r)] / x


def step(x):
    return (3*x+1)//2 if x % 2 else x//2


def compute(n):
    parent = array('I', range(n))

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    for x in range(1, n):
        y = step(x)
        if y < n:
            a, b = find(x), find(y)
            parent[max(a, b)] = min(a, b)
    # Every incoming boundary edge has even source. Every exit has odd source.
    floors = {}
    terms = {}
    for x in range((2*n-1)//3, 2*n):
        y = step(x)
        if (x < n) == (y < n):
            continue
        a = find(min(x, y))
        if a in (0, 1):
            continue
        w = UNIT * mass(x) * (1 if y < n else -1)
        floors[a] = floors.get(a, 0) + w.numerator // w.denominator
        terms[a] = terms.get(a, 0) + 1
    lo = sum(max(0, v) for v in floors.values())
    hi = sum(max(0, v + terms[a]) for a, v in floors.items())
    if n <= 8192:
        # Independent sum over all vertex charges, with no rounding.
        exact = {}
        for x in range(1, 2*n):
            if x < n:
                a = find(x)
                exact[a] = exact.get(a, 0) - mass(x)
            if (y := step(x)) < n:
                a = find(y)
                exact[a] = exact.get(a, 0) + mass(x)
        total = sum(max(0, v) for a, v in exact.items() if a not in (0, 1))
        assert lo <= UNIT * total <= hi
    return lo, hi


if __name__ == '__main__':
    for k in range(1, 1+int(argv[1] if len(argv) > 1 else '4')):
        n = 2*16**k
        lo, hi = compute(n)
        print(f'k={k} N={n} opt in [{lo},{hi}] / {UNIT}', flush=True)
