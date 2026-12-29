import Std
namespace EntryWindow

def step (b : Nat) := if b%2=0 then b/2 else (3*b+1)/2
def run (b : Nat) : Nat → Nat
 | 0 => b
 | i+1 => step (run b i)
def oddCount (b : Nat) : Nat → Nat
 | 0 => 0
 | i+1 => oddCount b i + run b i % 2

theorem splitRun (b n i : Nat) : run b (n+i) = run (run b n) i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    change step (run b (n+i)) = step (run (run b n) i)
    rw [ih]
theorem splitCount (b n i : Nat) :
    oddCount b (n+i) = oddCount b n + oddCount (run b n) i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    change oddCount b (n+i) + run b (n+i) % 2 =
      oddCount b n + (oddCount (run b n) i + run (run b n) i % 2)
    rw [ih,splitRun,Nat.add_assoc]

-- t indexes the spine. i is the number of steps taken by b.
def Entry (x b t i k : Nat) :=
  run b i = run x t ∧ oddCount b i = k ∧
  ∀ j, j<i → ∀ l, run b j ≠ run x l

theorem cut {x b n t i k : Nat} (e : Entry x b t i k) (h : n≤i) :
    Entry x (run b n) t (i-n) (k-oddCount b n) := by
  have c := splitCount b n (i-n)
  rw [Nat.add_sub_of_le h] at c
  refine ⟨?_,?_,?_⟩
  · rw [← splitRun,Nat.add_sub_of_le h,e.1]
  · have := e.2.1
    omega
  · intro j hj l
    rw [← splitRun]
    exact e.2.2 _ (by omega) l

theorem unique {x b t u i j k l : Nat}
    (free : ∀ a d,run x a = run x d → a=d)
    (e : Entry x b t i k) (f : Entry x b u j l) :
    t=u ∧ i=j ∧ k=l := by
  have hi : i=j := by
    rcases Nat.lt_trichotomy i j with a|a|a
    · exact False.elim (f.2.2 i a t e.1)
    · exact a
    · exact False.elim (e.2.2 j a u f.1)
  subst j
  exact ⟨free _ _ (e.1.symm.trans f.1),rfl,e.2.1.symm.trans f.2.1⟩

theorem synchronous {x b t : Nat}
    (free : ∀ a d,run x a = run x d → a=d)
    (hit : run b t = run x t) (early : ∀ i, i<t → run b i ≠ run x i) :
    Entry x b t t (oddCount b t) := by
  refine ⟨hit,rfl,?_⟩
  intro i hi l he
  have h : run x t = run x (l+(t-i)) := by
    rw [← hit,splitRun x,← he,← splitRun,Nat.add_sub_of_le (Nat.le_of_lt hi)]
  have := free _ _ h
  have : l=i := by omega
  subst l
  exact early i hi he

-- In the comparison measure, z belongs to [N*3^r/2^n, 2*N*3^r/2^n).
def Window (N z n r : Nat) : Prop :=
  N*3^r ≤ z*2^n ∧ z*2^n < 2*(N*3^r)

theorem lengthUnique {N z n m r : Nat} (p : Window N z n r) (q : Window N z m r) :
    n=m := by
  have f : ∀ i j, Window N z i r → Window N z j r → ¬ i<j := by
    intro i j a b h
    have e := Nat.mul_le_mul_left z
      (Nat.pow_le_pow_right (show 0<2 by decide) (show i+1≤j by omega))
    rw [Nat.pow_succ,← Nat.mul_assoc] at e
    have := a.1
    have := b.2
    omega
  exact Nat.le_antisymm (Nat.le_of_not_lt (f m n q p)) (Nat.le_of_not_lt (f n m p q))

theorem oddUnique {N z n r s : Nat} (p : Window N z n r) (q : Window N z n s) :
    r=s := by
  have f : ∀ i j, Window N z n i → Window N z n j → ¬ i<j := by
    intro i j a b h
    have e := Nat.mul_le_mul_left N
      (Nat.pow_le_pow_right (show 0<3 by decide) (show i+1≤j by omega))
    rw [Nat.pow_succ,← Nat.mul_assoc] at e
    have := a.2
    have := b.1
    omega
  exact Nat.le_antisymm (Nat.le_of_not_lt (f s r q p)) (Nat.le_of_not_lt (f r s p q))

theorem charge {x N z n m r s i j k l t u : Nat}
    (free : ∀ a d,run x a = run x d → a=d)
    (e : Entry x z t i k) (f : Entry x z u j l)
    (p : Window N z n r) (q : Window N z m s)
    (same : n+i=m+j ∨ r+k=s+l) : n=m ∧ r=s := by
  have h := unique free e f
  rcases same with a|a
  · have : n=m := by omega
    subst m
    exact ⟨rfl,oddUnique p q⟩
  · have : r=s := by omega
    subst s
    exact ⟨lengthUnique p q,rfl⟩

#print axioms cut
#print axioms unique
#print axioms synchronous
#print axioms lengthUnique
#print axioms oddUnique
#print axioms charge
end EntryWindow

