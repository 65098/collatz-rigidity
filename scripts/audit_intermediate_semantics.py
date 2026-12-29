"""Independent finite checks and Lean probes. Run after the External build."""
from fractions import Fraction as Q
from itertools import combinations_with_replacement, product
from pathlib import Path
import os
import subprocess


def step(x):
    return (3*x+1)//2 if x % 2 else x//2


def jump(x):
    z = 3*x+1
    p = z & -z
    return z//p, p.bit_length()-1


def ancestor(y, d, h):
    seen = set()
    todo = [(y, 0, 0)]
    while todo:
        x, r, e = todo.pop()
        assert x % 2 and x % 3
        b = 2**e*y - 3**r*x
        assert 0 <= b*2**r <= 2**e*(3**r-2**r)
        seen.add(x)
        if r < d:
            for a in range(1, h-e+1):
                z, rem = divmod(2**a*x-1, 3)
                if rem == 0 and z % 3:
                    assert jump(z) == (x, a)
                    todo.append((z, r+1, e+a))
    return seen


def inverse_tests():
    d, h = 3, 12
    sizes = []
    for y in range(100001, 100301, 2):
        if not y % 3:
            continue
        A = Q(3, 2)**d
        assert 4*3**(2*d)*A < y and 2**h*A*A < y
        data = ancestor(y, d, h)
        sizes.append(len(data))
        assert len({a*b for a,b in combinations_with_replacement(data,2)}) == len(data)*(len(data)+1)//2
    print("inverse roots/min/max/total", len(sizes), min(sizes), max(sizes), sum(sizes))
    s = [1,5,7,25]
    assert len({a*b for a,b in combinations_with_replacement(s[:3],2)}) == 6
    energy = sum(Q(1,a*b*c*d) for a,b,c,d in product(s,repeat=4)
                 if a*b == c*d and sorted((a,b)) != sorted((c,d)))
    assert energy == Q(4,625) <= Q(4,25)*sum(Q(1,x) for x in s)**3
    for z in range(1,1000,2):
        a, b = z, 4*z+1
        u, v = Q(1,a), Q(4,b)
        assert u != v
        for _ in range(12):
            u *= Q(3*a,3*a+1)
            v *= Q(3*b,3*b+1)
            a, b = jump(a)[0], jump(b)[0]
            assert a == b and u == v


def periods():
    table = [[Q(1)]]
    for n in range(1,6):
        prev = table[-1]
        q = 3**n
        m = 2*len(prev)
        row = []
        for y in range(q):
            # One exponent period, followed by exact geometric summation.
            value = sum(3 * 2**(m-j)*prev[((2**j*y-1)//3) % len(prev)]
                        for j in range(1,m+1) if 2**j*y % 3 == 1)
            row.append(Q(value,2**m-1))
        assert sum(row) == q
        for y in range(q):
            branch = sum(prev[x%len(prev)] for x in range(1,m,2) if step(x)%q == y)
            assert 2*row[y] == row[2*y%q] + 3*branch
            assert (row[y] > 0) == (y%3 != 0)
        table.append(row)
    assert table[1] == [0,1,2]
    assert sum((table[1][y%3]/y)**2 for y in (1,3,5)) == Q(29,25)

    def mass(x):
        if not x:
            return 0
        r = table[(x.bit_length()-1)//4+2]
        return r[x % len(r)]/x

    def charge(y):
        return sum(mass(x) for x in range(2*y+1) if step(x)==y) - mass(y)

    values = [charge(y) for y in range(257)]
    assert values[0] == 0 and min(values) < 0 < max(values)
    for m in (1,2,4,16,256,257):
        assert sum(values[:m]) == sum(mass(x)*(int(step(x)<m)-int(x<m)) for x in range(2*m))
    print("charges +/-/0", sum(c>0 for c in values), sum(c<0 for c in values), values.count(0))


def spectrum():
    count = 0
    for h in range(4):
        n = 2**h
        for mask in range(2**n):
            count += 1
            f = [(mask >> i)&1 for i in range(n)]
            hats = [sum((-1)**((k&i).bit_count())*f[i] for i in range(n)) for k in range(n)]
            assert sum(x*x for x in hats[1:]) == sum(f)*(n-sum(f))
            for r in range(h):
                m = 2**r
                diff = [sum(f[u::2*m])-sum(f[u+m::2*m]) for u in range(m)]
                assert sum(x*x for x in hats[m:2*m]) == m*sum(x*x for x in diff)
    print("binary labels", count)


CHECK = r"""import EventualFloorFlow
import FloorGoodDensity
import PeriodMean
import FloorTransferHigh
import TreeSidonHeight
import FloorWalshBand
open CrossScale Clock24 GateTest FloorAtomTail
theorem exit_bad {N y : ℕ} (e : EventualFloorFlow.exit N y) :
    0 < y ∧ ¬ Converges y := by
  have o := (EventualFloorFlow.location e).2.2.1
  refine ⟨by omega, fun g => ?_⟩
  have c : Converges (T y) := (WordCover.reach y 1).mp g
  obtain ⟨n,h⟩ := c
  have d := e.2.trans (FloorAtomTail.min_le (T y) n)
  have l:=e.1
  change run (T y) n = 1 at h
  omega
theorem good_bad {b : ℕ} (p : 1 < b) (a : good b) : ¬ Converges b := by
  rintro ⟨i,t⟩
  change run b i = 1 at t
  have := a.2.2 i
  omega
example : ¬ EventualFloorFlow.exit 4 3 := by
  intro e
  exact (exit_bad e).2 ⟨5, by decide⟩
#print axioms exit_bad
#print axioms good_bad
theorem one_good : good 1 :=
  ⟨by decide, by decide, fun i => GateTest.pos 1 i (by decide)⟩
theorem zero_clock (e : ℝ) : ¬ PeriodTail.small 0 e := by
  intro h
  simpa using h ∅ (Finset.empty_subset _) (by simp)
example : Q1Retention.S 1 = 1 := by
  unfold Q1Retention.S
  rw [show T 1 = 2*1 by rfl, Q1Retention.ev, Q1Retention.od _ (by decide)]
example : 0 < EventualMinimum.mass 1 := (FloorGoodDensity.classify 1).mpr one_good
#print axioms one_good
#print axioms zero_clock

"""


def main():
    if not __debug__:
        raise SystemExit("Run without Python optimization to enable assertions.")
    inverse_tests()
    periods()
    spectrum()
    root = Path(__file__).resolve().parents[1] / "External"
    work = (root / (os.environ.get("DENSITY_WORK") or "../.lake/density")).resolve()
    paths = [work/"bridge", work/"upstream/.lake/build/lib/lean", work/"local",
             *sorted(work.glob("deps/*/.lake/build/lib/lean"))]
    lean = str(Path(os.environ["DENSITY_LEAN_BIN"]).resolve()/"lean") if os.getenv("DENSITY_LEAN_BIN") else "lean"
    env = dict(os.environ, ELAN_TOOLCHAIN=(root/"lean-toolchain").read_text().strip(),
               LEAN_PATH=os.pathsep.join(map(str,paths)))
    subprocess.run([lean, "-DwarningAsError=true", "--stdin"], cwd=root, input=CHECK,
                   env=env, text=True, check=True)


if __name__ == "__main__":
    main()

