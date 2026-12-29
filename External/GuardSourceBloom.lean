-- Lean 4.30.0-rc2. A full finite tree of true boundaries, any prescribed block width.
import GuardSourcePath
namespace GuardSourceBloom
open GuardSourceTower LockGoal Filter Classical GateTest
noncomputable section

def Ext (S : ℕ → Finset ℕ) (w r h x : ℕ) :=
  ∃ j, h+w<j ∧ ∃ y∈S j, y%2^(h+1+w)=x+2^(h+1)*r
def miss (S : ℕ → Finset ℕ) (w r h : ℕ) :=
  (S h).filter fun x => ¬Ext S w r h x
def holes (S : ℕ → Finset ℕ) (w r h : ℕ) :=
  (miss S w r h).image fun x => x+2^(h+1)*r
def nextRow (S : ℕ → Finset ℕ) (w h : ℕ) :=
  (S h).filter fun x => ∀ r<2^w, Ext S w r h x

theorem cap {S : ℕ → Finset ℕ} (u : ∀ h, S h⊆Finset.range (2^(h+1))) (w r H x : ℕ) :
    ((Finset.range H).filter fun i => x%2^(i+1+w)∈holes S w r i).card ≤ w+1 := by
  let V := (Finset.range H).filter fun i => x%2^(i+1+w)∈holes S w r i
  by_cases a : V.Nonempty
  · let i := V.min' a
    obtain ⟨z,b,e⟩ := Finset.mem_image.mp (Finset.mem_filter.mp (V.min'_mem a)).2
    have sub : V ⊆ Finset.Ico i (i+(w+1)) := by
      intro j t
      refine Finset.mem_Ico.mpr ⟨V.min'_le j t,?_⟩
      by_contra! l
      obtain ⟨y,d,f⟩ := Finset.mem_image.mp (Finset.mem_filter.mp t).2
      have p := (Finset.mem_filter.mp d).1
      have v := congrArg (·%2^(j+1)) f
      dsimp only at v
      rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (Finset.mem_range.mp (u _ p)),
        Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega))] at v
      apply (Finset.mem_filter.mp b).2
      refine ⟨j,by omega,y,p,?_⟩
      rw [v,Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega)),e]
    exact (Finset.card_le_card sub).trans (by simp)
  change V.card ≤ _
  simp [Finset.not_nonempty_iff_eq_empty.mp a]

theorem paid {S : ℕ → Finset ℕ} (u : ∀ h, S h⊆Finset.range (2^(h+1)))
    {w r : ℕ} (l : r<2^w) : Summable (mass (miss S w r)) := by
  apply summable_of_sum_range_le (c:=((w+1:ℕ):ℝ)*2^w) (fun i => by unfold mass;positivity)
  intro H
  let A := Finset.range (2^(H+w))
  have b (i) (a : i∈Finset.range H) :
      mass (miss S w r) i * 2^H ≤ ∑ x∈A, if x%2^(i+1+w)∈holes S w r i then (1:ℝ) else 0 := by
    have p : i+1≤H := Finset.mem_range.mp a
    have d : holes S w r i⊆Finset.range (2^(i+1+w)) := by
      intro y m
      obtain ⟨z,v,rfl⟩ := Finset.mem_image.mp m
      have q := Nat.mul_le_mul_left (2^(i+1)) l
      rw [Nat.mul_succ,← pow_add] at q
      have := Finset.mem_range.mp (u _ (Finset.mem_filter.mp v).1)
      apply Finset.mem_range.mpr;omega
    have c : (holes S w r i).card=(miss S w r i).card :=
      Finset.card_image_of_injective _ (fun _ _ e => Nat.add_right_cancel e)
    have z := lift d (Nat.add_le_add_right p w)
    rw [c,Nat.add_sub_add_right] at z
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
    unfold mass
    rw [div_mul_eq_mul_div,mul_div_assoc,← show (2:ℝ)^(H-(i+1))=2^H/2^(i+1) by
        rw [eq_div_iff (by positivity),← pow_add,Nat.sub_add_cancel p]]
    exact_mod_cast z
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ)<2^H)
  rw [Finset.sum_mul]
  apply (Finset.sum_le_sum b).trans
  rw [Finset.sum_comm]
  apply le_trans _ (by simp [A,pow_add];ring_nf;exact le_rfl : (∑ _x∈A, ((w+1:ℕ):ℝ))≤_)
  apply Finset.sum_le_sum
  intro x _
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast cap u w r H x

theorem retain {S : ℕ → Finset ℕ} (u : ∀ h, S h⊆Finset.range (2^(h+1)))
    (n : ¬Summable (mass S)) (w : ℕ) : ¬Summable (mass (nextRow S w)) := by
  intro s
  have z : Summable fun h => ∑ r∈Finset.range (2^w), mass (miss S w r) h :=
    summable_sum fun r a => paid u (Finset.mem_range.mp a)
  apply n
  apply Summable.of_nonneg_of_le (fun i => by unfold mass;positivity) _ (s.add z)
  intro h
  have sub : S h ⊆ nextRow S w h ∪ (Finset.range (2^w)).biUnion (fun r => miss S w r h) := by
    intro x m
    apply Finset.mem_union.mpr
    by_cases a : ∀ r<2^w, Ext S w r h x
    · exact .inl (Finset.mem_filter.mpr ⟨m,a⟩)
    push Not at a
    obtain ⟨r,l,g⟩ := a
    exact .inr (Finset.mem_biUnion.mpr ⟨r,Finset.mem_range.mpr l,Finset.mem_filter.mpr ⟨m,g⟩⟩)
  simp only [mass,← Finset.sum_div,← add_div,← Nat.cast_sum,← Nat.cast_add]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr ((Finset.card_le_card sub).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _)))) (by positivity)

def tree (w : ℕ) : ℕ → ℕ → Finset ℕ
  | 0 => core
  | d+1 => nextRow (tree w d) w

theorem sub (w d h : ℕ) : tree w d h ⊆ core h := by
  induction d with
  | zero => exact Finset.Subset.refl _
  | succ d ih => exact (Finset.filter_subset _ _).trans ih

theorem forced (bad : ∃ x, 0<x ∧ ¬Converges x) (w d : ℕ) :
    ¬Summable (mass (tree w d)) := by
  induction d with
  | zero =>
    intro s
    obtain ⟨x,p,n⟩ := bad
    exact n (CollatzGoal.criterion.mpr (LockGoal.sufficient s
      (Eventually.of_forall fun h => (GuardSourceMenu.optimal _ _).mpr le_rfl)) x p)
  | succ d ih =>
    apply retain _ ih
    intro h x a
    have := (Finset.mem_filter.mp (Finset.mem_filter.mp (sub w d h a)).1).1
    rwa [pow_succ']
#print axioms paid
#print axioms forced
end
end GuardSourceBloom
