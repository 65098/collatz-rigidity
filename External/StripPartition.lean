-- Simultaneous choice of a gate for all lengths of the persistent test.
import StripRoot
import ExitOutside
namespace StripPartition
open StripRoot ExitRecord GuardArmStrip PrimitiveRoots OddCharge WordCover Classical
noncomputable section
def enough (R A x : ℕ) := (∃ u<R, matchAt A.sqrt A u x) ∨
    (∃ u<R, matchAt A.sqrt A u (x+1))
def counted (R A T L h x : ℕ) := (2^h≤x ∧ Strip T L x) ∧ enough R A x
def part (R A T L : ℕ) :=
  ∑ h ∈ Finset.range (T+2), (tally (counted R A T L h) (2*2^h):ℝ)/2^h
def rest (R A T L : ℕ) :=
  ∑ h ∈ Finset.range (T+2),
    (tally (fun x => (2^h≤x ∧ Strip T L x) ∧ ¬enough R A x) (2*2^h):ℝ)/2^h

theorem splitTotal (R A T L : ℕ) :
    GuardArmStrip.total T L=part R A T L+rest R A T L := by
  unfold GuardArmStrip.total mass part rest
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro h _
  rw [←add_div,← Nat.cast_add]
  have e (n : ℕ) : tally (fun x => 2^h≤x ∧ Strip T L x) n =
      tally (counted R A T L h) n+
      tally (fun x => (2^h≤x ∧ Strip T L x) ∧ ¬enough R A x) n := by
    unfold tally counted
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [bill,ih]
      have a : bit (2^h≤n ∧ Strip T L n) =
          bit ((2^h≤n ∧ Strip T L n) ∧ enough R A n) +
          bit ((2^h≤n ∧ Strip T L n) ∧ ¬enough R A n) := by
        by_cases v : enough R A n <;> by_cases w : 2^h≤n ∧ Strip T L n <;> simp [bit,v,w]
      rw [a];ac_rfl
  rw [e]

theorem one (S : Finset ℕ) (R : ℕ) (clean : ∀ A∈S, ¬lossAt R A) (x : ℕ) :
    (∑ A ∈ S, bit (∃ u<R, matchAt A.sqrt A u x))≤1 := by
  by_cases z : ∃ A∈S, ∃ u<R, matchAt A.sqrt A u x
  · obtain ⟨A,k,w⟩ := z
    rw [Finset.sum_eq_single_of_mem A k]
    · simp [bit,w]
    · intro B f v
      apply if_neg
      intro q
      exact v (once (L:=Nat.sqrt) (fun _ _ l => Nat.sqrt_le_sqrt l) ⟨clean B f,q⟩ ⟨clean A k,w⟩)
  · apply le_trans (b:=0) _ (by omega)
    apply le_of_eq
    exact Finset.sum_eq_zero (fun A p => if_neg (fun e => z ⟨A,p,e⟩))

theorem both (S : Finset ℕ) (R : ℕ) (clean : ∀ A∈S, ¬lossAt R A)
    (T L h n : ℕ) :
    (∑ A ∈ S, tally (counted R A T L h) n)≤2*tally (fun x => 2^h≤x ∧ Strip T L x) n := by
  unfold tally
  induction n with
  | zero => simp [bill]
  | succ n ih =>
    simp only [bill,Finset.sum_add_distrib,mul_add]
    apply Nat.add_le_add ih
    by_cases q : 2^h≤n ∧ Strip T L n
    · rw [show bit (2^h≤n ∧ Strip T L n)=1 by simp [bit,q],Nat.mul_one]
      apply le_trans _ (Nat.add_le_add (one S R clean n) (one S R clean (n+1)))
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro A _
      simp only [counted,q,true_and,enough,bit]
      split <;> split <;> split <;> first | omega | rename_i u v w;exact (u.elim v w).elim
    · simp [counted,bit,q]

theorem portfolio (S : Finset ℕ) (R : ℕ) (clean : ∀ A∈S, ¬lossAt R A) (T L : ℕ) :
    (∑ A ∈ S, part R A T L) ≤ 2*GuardArmStrip.total T L := by
  unfold part GuardArmStrip.total mass
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro h _
  simp only [div_eq_mul_inv,← Finset.sum_mul,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast both S R clean T L h _

theorem choose : ∃ C : ℝ, 0≤C ∧ ∀ (S : Finset ℕ) (R : ℕ), S.Nonempty →
    (∀ A∈S, ¬lossAt R A) → ∀ T, ∃ A∈S, ∀ L,
    S.card * (GuardArmStrip.total T L-rest R A T L) ≤ 4 + 2*C*((T+1).sqrt+1:ℝ) := by
  obtain ⟨C,g,c⟩ := allTimes
  refine ⟨C,g,?_⟩
  intro S R n v T
  obtain ⟨A,a,u⟩ := Finset.exists_min_image S (fun i => part R i T 0) n
  refine ⟨A,a,fun L => ?_⟩
  have e : part R A T L≤part R A T 0 := by
    unfold part;apply Finset.sum_le_sum
    intro h _
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Nat.cast_le.mpr
    unfold tally;apply HubVariance.mono
    intro x _
    by_cases b : counted R A T L h x
    · have z : counted R A T 0 h x := ⟨⟨b.1.1,fun j => b.1.2 ⟨j.val,by have := j.isLt;omega⟩⟩,b.2⟩
      simp [bit,b,z]
    · simp [bit,b]
  rw [splitTotal R A T L,add_sub_cancel_right]
  have f : (∑ _i ∈ S, part R A T L)≤∑ i ∈ S, part R i T 0 :=
    Finset.sum_le_sum (fun i p => e.trans (u i p))
  rw [Finset.sum_const,nsmul_eq_mul] at f
  linarith [portfolio S R v T 0,c T 0]
#print axioms splitTotal
#print axioms portfolio
#print axioms StripPartition.choose
end
end StripPartition
