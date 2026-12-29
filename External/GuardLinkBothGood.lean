-- Lean 4.30.0-rc2. Bad columns are scarce on either side of actual adjacent integers.
import GuardLinkBothLoss
namespace GuardLinkBothGood
open Clock24 CrossScale Finset OddCharge GuardLinkBothBias
def Good (B x : ℕ) := x<2^B ∧ 100*odds x B≤57*B ∧ loss x B≤2^B*2^(B/1000)
variable {B : ℕ}
theorem small (h : 1000000≤B) : B+2≤2^(B/2000) := by
  have w := Nat.mul_le_mul_left (2^20) (Nat.lt_two_pow_self (n:=B/2000-20))
  rw [←pow_add,show 20+(B/2000-20)=B/2000 by omega] at w
  omega
theorem few (h : 1000000≤B) (S : Finset ℕ) (s : ∀ x∈S,x<2^B)
    (v : ∀ x∈S,¬Good B x) : S.card≤2^(B-B/2000+1) := by
  let P := S.filter (fun x => 57*B<100*odds x B)
  let Q := S \ P
  have p : P.card≤2^(987*B/1000) := by
    let w := fun x => 4^odds x B*3^(B-odds x B)
    have m : ∑ x∈P,w x≤7^B := by
      apply le_trans _ (ForestOddsWeight.weight B).le
      exact sum_le_sum_of_subset_of_nonneg (fun x X => mem_range.mpr (s x (mem_filter.mp X).1))
        (fun _ _ _ => Nat.zero_le _)
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0<7^B)
    rw [←smul_eq_mul,←sum_const]
    apply le_trans _ (Nat.mul_le_mul_left _ m)
    rw [mul_sum]
    exact sum_le_sum fun x X => (ForestOddsPrice.price h (ForestGateFiber.oddCount x B) (mem_filter.mp X).2).le
  have q : Q.card≤2^(B-B/2000) := by
    have m : ∑ x∈Q,loss x B≤2^B*2^B*B := by
      apply le_trans _ (GuardLinkBothLoss.total B)
      exact sum_le_sum_of_subset_of_nonneg (fun x X => mem_range.mpr (s x (mem_sdiff.mp X).1))
        (fun _ _ _ => Nat.zero_le _)
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0<2^B*2^(B/1000))
    calc
      _ = ∑ _x∈Q,2^B*2^(B/1000) := by simp
      _ ≤ ∑ x∈Q,loss x B := by
        apply sum_le_sum
        intro x X
        obtain ⟨r,t⟩ := mem_sdiff.mp X
        have f : 100*odds x B≤57*B := le_of_not_gt fun e => t (mem_filter.mpr ⟨r,e⟩)
        exact (lt_of_not_ge fun e => v x r ⟨s x r,f,e⟩).le
      _ ≤ _ := m.trans (by
        apply (Nat.mul_le_mul_left _ ((show B≤B+2 by omega).trans (small h))).trans
        simp only [←pow_add]
        exact Nat.pow_le_pow_right (by decide) (by omega))
  have r := p.trans (Nat.pow_le_pow_right (by decide : 0<2) (by omega : 987*B/1000≤B-B/2000))
  have e : Q.card=S.card-P.card := card_sdiff_of_subset (filter_subset ..)
  rw [pow_succ];omega
open Classical
noncomputable section
def pairs (n : ℕ) := (pool n).filter (fun i => Good (n+1) (2*i) ∧ Good (n+1) (2*i+1))
theorem many {n : ℕ} (h : 1000000≤n+1) :
    2^((n+1)-(n+1)/2000+2)<(pairs n).card := by
  let bad := fun b => (pool n).filter (fun i => ¬Good (n+1) (2*i+b))
  have f (b) (l : b≤1) : (bad b).card≤2^((n+1)-(n+1)/2000+1) := by
    let F := fun i => 2*i+b
    have inj : Function.Injective F := by intro x y e;unfold F at e;omega
    rw [←card_image_of_injective (bad b) inj]
    apply few h
    · intro x X
      obtain ⟨i,I,rfl⟩ := mem_image.mp X
      have := mem_range.mp (mem_filter.mp (mem_filter.mp I).1).1
      rw [pow_succ];unfold F;omega
    intro x X
    obtain ⟨i,I,rfl⟩ := mem_image.mp X
    exact (mem_filter.mp I).2
  have z : pool n ⊆ pairs n ∪ (bad 0 ∪ bad 1) := by
    intro i I
    by_cases p : Good (n+1) (2*i)
    · by_cases q : Good (n+1) (2*i+1)
      · exact mem_union_left _ (mem_filter.mpr ⟨I,p,q⟩)
      exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨I,q⟩))
    exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨I,by simpa using p⟩))
  have m := (card_le_card z).trans ((card_union_le ..).trans
    (Nat.add_le_add_left ((card_union_le ..).trans (Nat.add_le_add (f 0 (by decide)) (f 1 (by decide)))) _))
  have a : n+1≤2^((n+1)/2000-10) := by
    have w := Nat.mul_le_mul_left (2^20) (Nat.lt_two_pow_self (n:=(n+1)/2000-30))
    rw [←pow_add,show 20+((n+1)/2000-30)=(n+1)/2000-10 by omega] at w
    omega
  by_contra! r
  have b : (pool n).card≤2^((n+1)-(n+1)/2000+3) := by
    rw [show (n+1)-(n+1)/2000+3=(n+1)-(n+1)/2000+2+1 by omega,pow_succ]
    rw [show (n+1)-(n+1)/2000+2=(n+1)-(n+1)/2000+1+1 by omega,pow_succ] at r ⊢;omega
  have c := (GuardLinkBothBias.many n).trans (Nat.mul_le_mul b a)
  rw [←pow_add] at c
  exact c.not_gt (Nat.pow_lt_pow_right (by decide) (by omega))
#print axioms many
end
end GuardLinkBothGood
