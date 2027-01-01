import Q1Weighted

/-! Actual odd iterates and the two synchronization tests. -/
noncomputable section
open Finset
namespace RankAudit.Clock
open scoped Classical

def oddPart (x : ℕ) : ℕ := x / 2 ^ x.factorization 2
def S (x : ℕ) : ℕ := oddPart (3*x+1)
def step (x : ℕ) : ℕ := if x%2=0 then x/2 else (3*x+1)/2
def run (x t : ℕ) : ℕ := step^[t] x
def clock (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | t+1 => x%2 + clock (step x) t

def Sync (x z t h : ℕ) : Prop := run x t = run z t ∧ clock z t = clock x t + h

theorem oddPart_odd (x : ℕ) (h : x%2 = 1) : oddPart x = x := by
  exact (Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ Nat.prime_two).mpr (Or.inr (by omega))

theorem oddPart_double (x : ℕ) : oddPart (2*x) = oddPart x := by
  simpa only [oddPart,pow_one] using Nat.ordCompl_self_pow_mul x 1 Nat.prime_two

theorem oddPart_is_odd (x : ℕ) (hx : 0 < x) : oddPart x % 2 = 1 := by
  have nd : ¬2 ∣ oddPart x := Nat.not_dvd_ordCompl Nat.prime_two hx.ne'
  omega

theorem compose (x t u : ℕ) :
    run x (t+u) = run (run x t) u ∧ clock x (t+u) = clock x t + clock (run x t) u := by
  induction t generalizing x with
  | zero => simp [run,clock]
  | succ t ih =>
    rw [Nat.succ_add]
    have e := ih (step x)
    simp only [run, Function.iterate_succ_apply, clock] at *
    exact ⟨e.1, by rw [e.2,Nat.add_assoc]⟩

theorem clock_le (x t : ℕ) : clock x t ≤ t := by
  induction t generalizing x with
  | zero => simp [clock]
  | succ t ih => rw [clock]; have := ih (step x); omega

theorem norm_run (x k : ℕ) : run (2^k*x) k = x ∧ clock (2^k*x) k = 0 := by
  induction k with
  | zero => simp [run,clock]
  | succ k ih =>
    rw [pow_succ', Nat.mul_assoc]
    have e (z : ℕ) : step (2*z) = z := by simp [step]
    simp only [run, Function.iterate_succ_apply, clock, e] at *
    exact ⟨ih.1,by rw [ih.2];omega⟩

theorem one (x : ℕ) (hx : x%2=1) : ∃ t, run x t = S x ∧ clock x t = 1 := by
  have e : 2*step x = 3*x+1 := by simp only [step,hx]; split <;> omega
  have st : oddPart (step x) = S x := by
    unfold S
    rw [← e,oddPart_double]
  let k := (step x).factorization 2
  have f : 2^k*oddPart (step x) = step x := Nat.ordProj_mul_ordCompl_eq_self _ _
  have z := norm_run (oddPart (step x)) k
  rw [f,st] at z
  refine ⟨k+1, ?_,?_⟩
  · exact z.1
  · rw [clock,hx,z.2]

theorem realise (x r : ℕ) (hx : x%2=1) :
    ∃ t, run x t = S^[r] x ∧ clock x t = r := by
  induction r generalizing x with
  | zero => exact ⟨0,rfl,rfl⟩
  | succ r ih =>
    obtain ⟨t,ht,ct⟩ := one x hx
    obtain ⟨u,hu,cu⟩ := ih (S x) (oddPart_is_odd _ (by omega))
    obtain ⟨a,b⟩ := compose x t u
    rw [ht,hu] at a
    rw [ct,ht,cu] at b
    exact ⟨t+u,a,by omega⟩

theorem decode (x t : ℕ) :
    S^[clock x t] (oddPart x) = oddPart (run x t) := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    have j := ih (step x)
    change S^[clock x (t+1)] (oddPart x) = oddPart (run (step x) t)
    rw [← j,clock]
    by_cases h : x%2=0
    · have e : 2*step x = x := by rw [step,if_pos h];omega
      have w : oddPart x = oddPart (step x) := (congrArg oddPart e.symm).trans (oddPart_double (step x))
      rw [h,zero_add,w]
    · have hx : x%2=1 := by omega
      have e : 2*step x = 3*x+1 := by rw [step,if_neg h];omega
      rw [hx,Nat.add_comm,Function.iterate_succ_apply,oddPart_odd x hx]
      unfold S
      rw [← e,oddPart_double]

/-- The extra h belongs to the smaller arm. Equality of endpoints alone is insufficient. -/
theorem transfer {x z y r t h : ℕ}
    (hx : x%2=1) (hz : z%2=1) (hy : y%2=1)
    (reach : S^[r] x = y) (time : t ≤ r) (meet : Sync x z t h) :
    S^[r+h] z = y := by
  obtain ⟨E,he,ce⟩ := realise x r hx
  have ht : t ≤ E := time.trans (ce ▸ clock_le x E)
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le ht
  obtain ⟨a,b⟩ := compose x t u
  obtain ⟨c,d⟩ := compose z t u
  rw [← meet.1] at c d
  rw [meet.2] at d
  have q : clock z (t+u) = r+h := by omega
  have fin : run z (t+u) = y := c.trans (a.symm.trans (he.trans reach))
  have dec := decode z (t+u)
  rw [q,fin,oddPart_odd z hz,oddPart_odd y hy] at dec
  exact dec

def tree (y X b d : ℕ) : Finset ℕ := (range (X+1)).filter fun x =>
  x%2 = 1 ∧ ∃ r, b ≤ r ∧ r ≤ d ∧ S^[r] x = y

theorem mem_tree {x y X b d : ℕ} :
    x ∈ tree y X b d ↔ x ≤ X ∧ x%2=1 ∧ ∃ r, b ≤ r ∧ r ≤ d ∧ S^[r] x = y := by
  simp only [tree,mem_filter,mem_range,Nat.lt_succ_iff]

theorem positive (y X b d : ℕ) : Pos (tree y X b d) := by
  intro x hx
  have := (mem_tree.mp hx).2.1
  omega

def early (T : Finset ℕ) (y t : ℕ) := T.filter fun x => ∃ r < t, S^[r] x = y
def top (T : Finset ℕ) (y d : ℕ) := T.filter fun x => S^[d] x = y
def cap (T : Finset ℕ) (X : ℕ) := T.filter fun x => X < x+2
def missAdd (T : Finset ℕ) (t : ℕ) := T.filter fun x => ¬Sync x (x+2) t 0
def missDiv (T : Finset ℕ) (t : ℕ) := T.filter fun x => 3 ∣ x ∧ ¬Sync x (x/3) t 1

theorem breaks_le (y X b d t : ℕ) (hy : y%2=1) :
    let T := tree y X b d
    (breaks T).card ≤ (early T y t).card + (cap T X).card + (missAdd T t).card := by
  let T := tree y X b d
  have inc : breaks T ⊆ (early T y t ∪ cap T X) ∪ missAdd T t := by
    intro x h
    obtain ⟨hx,out⟩ := mem_filter.mp h
    obtain ⟨_,par,r,rb,rd,hr⟩ := mem_tree.mp hx
    by_cases a : r < t
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hx,r,a,hr⟩))
    by_cases c : X < x+2
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hx,c⟩))
    by_cases m : Sync x (x+2) t 0
    · have z := transfer par (by omega) hy hr (by omega) m
      exact (out (mem_tree.mpr ⟨by omega,by omega,r,rb,rd,z⟩)).elim
    exact mem_union_right _ (mem_filter.mpr ⟨hx,m⟩)
  exact ((card_le_card inc).trans (card_union_le _ _)).trans
    (Nat.add_le_add (card_union_le _ _) le_rfl)

theorem holes_le (y X b d t : ℕ) (hy : y%2=1) :
    let T := tree y X b d
    (holes T).card ≤ (early T y t).card + (top T y d).card + (missDiv T t).card := by
  let T := tree y X b d
  have inc : holes T ⊆ (early T y t ∪ top T y d) ∪ missDiv T t := by
    intro x h
    obtain ⟨hx,p,out⟩ := mem_filter.mp h
    obtain ⟨xb,par,r,rb,rd,hr⟩ := mem_tree.mp hx
    by_cases a : r < t
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hx,r,a,hr⟩))
    by_cases c : r = d
    · subst r
      exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hx,hr⟩))
    by_cases m : Sync x (x/3) t 1
    · have z := transfer par (by omega) hy hr (by omega) m
      exact (out (mem_tree.mpr ⟨by omega,by omega,r+1,by omega,by omega,z⟩)).elim
    exact mem_union_right _ (mem_filter.mpr ⟨hx,p,m⟩)
  exact ((card_le_card inc).trans (card_union_le _ _)).trans
    (Nat.add_le_add (card_union_le _ _) le_rfl)

#print axioms transfer
#print axioms breaks_le
#print axioms holes_le
end RankAudit.Clock
