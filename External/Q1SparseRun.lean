-- Lean 4.30.0-rc2. Depends on the GuardMeterDebit bridge.
import GuardMeterDebit
namespace Q1SparseRun
open Finset Classical CrossScale GuardMeterRoots GuardMeterDebit PrimitiveRoots
noncomputable section

def rate (h : ℕ) := if h < 4096 then (2:ℝ) else |charge h|
def cost (k : ℕ) := ∑' j, rate (j+k)

theorem pos (h : ℕ) : 0 ≤ rate h := by unfold rate; split <;> positivity

theorem paid : Summable rate := by
  apply (summable_nat_add_iff 4096).mp
  apply ((summable_nat_add_iff 4096).mpr finiteCharge.abs).congr
  intro i
  simp [rate]

theorem tail : Filter.Tendsto cost Filter.atTop (nhds 0) :=
  tendsto_sum_nat_add rate

def Covered (P : ℕ → Prop) : Prop :=
  ∀ h, ∃ A : Menu, Legal h A ∧ ∀ x, P x → Hit (depth h) A x

theorem single (x : ℕ) : Covered (fun y => ∃ i, run x i = y) := by
  intro h
  refine ⟨fun _ => {x}, fun y _ => ?_, fun z e => ⟨x, by simp, e⟩⟩
  simpa only [card_singleton] using Nat.two_pow_pos (2*(h/8))

theorem cyclic : Covered (fun x => ∃ t, 0<t ∧ run x t=x) := by
  intro h
  refine ⟨fun y => {y}, fun y _ => ?_, ?_⟩
  · simpa only [card_singleton] using Nat.two_pow_pos (2*(h/8))
  rintro x ⟨t,p,e⟩
  have z (k : ℕ) : run x (k*t)=x := by
    induction k with
    | zero => simp [run]
    | succ k ih => rw [Nat.succ_mul,Clock24.shifted,ih,e]
  have g := Nat.le_mul_of_pos_right (depth h) p
  refine ⟨_, mem_singleton_self _, depth h*t-depth h, ?_⟩
  rw [←Clock24.shifted, Nat.add_sub_of_le g,z]

theorem density {P : ℕ → Prop} (a : Covered P) (h : ℕ) :
    (tally P (2*2^h) : ℝ)/2^h ≤ rate h := by
  unfold rate
  split
  next =>
    rw [div_le_iff₀ (by positivity),tallyEq]
    exact_mod_cast (card_filter_le (range (2*2^h)) P).trans_eq (card_range _)
  next l =>
    obtain ⟨A,u,b⟩ := a h
    apply (debit (by omega : 4096 ≤ h) P u u).trans
    have d : tally (rest h P A A) (2*2^h) = 0 := by
      rw [tallyEq,card_eq_zero]
      apply eq_empty_of_forall_notMem
      intro y m
      have w := (mem_filter.mp m).2
      exact w.2.2.1 (b y w.1)
    simpa [d] using le_abs_self (charge h)

theorem shell {P : ℕ → Prop} (a : Covered P) (h : ℕ) (S : Finset ℕ)
    (p : ∀ x∈S, 0<x ∧ P x ∧ x.log2 = h) :
    ∑ x ∈ S, (1:ℝ)/x ≤ rate h := by
  apply le_trans _ (density a h)
  have sub : S ⊆ (range (2*2^h)).filter P := by
    intro x m
    obtain ⟨q,e,f⟩ := p x m
    exact mem_filter.mpr ⟨mem_range.mpr (by rw [← pow_succ',← f]
                                            exact lt_of_not_ge fun w => (Nat.le_log2 q.ne').mpr w |>.not_gt (Nat.lt_succ_self _)),e⟩
  calc
    _ ≤ ∑ _x ∈ S, (1:ℝ)/2^h := by
      apply sum_le_sum
      intro x m
      obtain ⟨q,_,f⟩ := p x m
      apply one_div_le_one_div_of_le (by positivity)
      rw [←f]
      exact_mod_cast Nat.log2_self_le q.ne'
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,←mul_div_assoc,mul_one,tallyEq]
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card sub)) (by positivity)

theorem bound {P : ℕ → Prop} (a : Covered P) (k : ℕ) (S : Finset ℕ)
    (p : ∀ x∈S, 0<x ∧ P x ∧ k ≤ x.log2) :
    ∑ x ∈ S, (1:ℝ)/x ≤ cost k := by
  let f := fun x : ℕ => x.log2-k
  rw [←sum_fiberwise_of_maps_to (t:=S.image f) (g:=f) (fun _ m => mem_image_of_mem f m)]
  apply le_trans _ (((summable_nat_add_iff k).mpr paid).sum_le_tsum
    (S.image f) (fun i _ => pos (i+k)))
  apply sum_le_sum
  intro i _
  apply shell a (i+k)
  intro x m
  obtain ⟨q,e⟩ := mem_filter.mp m
  obtain ⟨h,b,w⟩ := p x q
  unfold f at e
  exact ⟨h,b,by omega⟩

theorem finite {x : ℕ} (k : ℕ) (S : Finset ℕ)
    (p : ∀ y∈S, 0<y ∧ (∃ i, run x i = y) ∧ k ≤ y.log2) :
    ∑ y ∈ S, (1:ℝ)/y ≤ cost k := bound (single x) k S p

theorem positive (x : ℕ) (e : 0<x) (i : ℕ) : 0 < run x i := by
  induction i with
  | zero => exact e
  | succ i ih => rw [run]; unfold T; split <;> omega

theorem summable {x : ℕ} (e : 0<x) (h : Function.Injective (run x)) :
    Summable (fun i => (1:ℝ)/run x i) := by
  apply summable_of_sum_le (c:=cost 0) (fun i => by positivity)
  intro S
  have b := finite (x:=x) 0 (S.image (run x)) (by
    intro y m
    obtain ⟨i,_,rfl⟩ := mem_image.mp m
    exact ⟨positive x e i,⟨i,rfl⟩,Nat.zero_le _⟩)
  rw [sum_image h.injOn] at b
  exact b

#print axioms tail
#print axioms cyclic
#print axioms density
#print axioms bound
#print axioms finite
#print axioms summable
end
end Q1SparseRun
