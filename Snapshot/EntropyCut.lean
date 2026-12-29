import Std

/-! First visits in the odd map. All counting and limit claims are separate. -/
namespace EntropyCut

variable (U : Nat → Nat)

def path (x : Nat) : Nat → Nat
  | 0 => x
  | i+1 => U (path x i)

theorem add (x i j : Nat) : path U x (i+j) = path U (path U x i) j := by
  induction j with
  | zero => rfl
  | succ j ih => exact congrArg U ih

def ToLow (x a t : Nat) : Prop :=
  path U x t = a ∧ ∀ i, i < t → a < path U x i

theorem uniqueTime {x a t s : Nat} (b : ToLow U x a t) (c : ToLow U x a s) : t=s := by
  rcases Nat.lt_trichotomy t s with q | q | q
  · have d := c.2 t q
    rw [b.1] at d
    omega
  · exact q
  · have d := b.2 s q
    rw [c.1] at d
    omega

theorem via {x y a t j : Nat} (hy : ToLow U x y t) (ha : ToLow U y a j)
    (h : a ≤ y) : ToLow U x a (t+j) := by
  constructor
  · rw [add, hy.1, ha.1]
  intro i hi
  by_cases lt : i < t
  · exact Nat.lt_of_le_of_lt h (hy.2 i lt)
  rw [show i=t+(i-t) by omega, add, hy.1]
  exact ha.2 _ (by omega)

-- Two distinct members of one inverse level cannot both be first visited.
theorem disjointLevel {x y z a t s j : Nat} (hy : ToLow U x y t) (hz : ToLow U x z s)
    (py : ToLow U y a j) (pz : ToLow U z a j) (ey : a ≤ y) (ez : a ≤ z) : y=z := by
  have eq := uniqueTime U (via U hy py ey) (via U hz pz ez)
  have st : t=s := by omega
  subst s
  exact hy.1.symm.trans hz.1

-- The root condition is needed only when identifying the global minimum.
theorem globalLow {x y a t j : Nat} (hy : ToLow U x y t) (ha : ToLow U y a j)
    (h : a ≤ y) (future : ∀ i, a ≤ path U a i) :
    (∃ i, path U x i=a) ∧ ∀ i, a ≤ path U x i := by
  have p := via U hy ha h
  refine ⟨⟨_,p.1⟩,?_⟩
  intro i
  by_cases lt : i < t+j
  · exact Nat.le_of_lt (p.2 i lt)
  rw [show i=(t+j)+(i-(t+j)) by omega, add, p.1]
  exact future _

def Sync (x y : Nat) := ∃ k, path U y k = path U x k

theorem later {x y k : Nat} (q : path U y k = path U x k) (n : Nat) (h : k ≤ n) :
    path U y n = path U x n := by
  rw [show n=k+(n-k) by omega, add, add U x, q]

-- Any two synchronising sources that meet have spent the same number of odd steps.
theorem sameClock {x y z i j : Nat}
    (free : ∀ u v, path U x u = path U x v → u=v)
    (sy : Sync U x y) (sz : Sync U x z)
    (meet : path U y i = path U z j) : i=j := by
  obtain ⟨k,hk⟩ := sy
  obtain ⟨l,hl⟩ := sz
  have q : path U y (i+(k+l)) = path U z (j+(k+l)) := by
    rw [add,add U z,meet]
  rw [later U hk _ (by omega),later U hl _ (by omega)] at q
  have e := free _ _ q
  omega

#print axioms disjointLevel
#print axioms globalLow
#print axioms sameClock
end EntropyCut
