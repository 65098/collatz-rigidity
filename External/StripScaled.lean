-- Lean 4.30.0-rc2. Adapts ForestAll's injection to a parent-dependent linear price.
import StripWeighted
namespace StripScaled
open StripStopping ForestReturn IslandPortReturn GuardSourceTower Classical GuardBloomCost
noncomputable section

def poor (S : ℕ → Finset ℕ) (C : ℝ) (w r h : ℕ) :=
  (S h).filter fun x => ∀ H, volume S (h+w) (x+2^(h+1)*r) H ≤ C*fee h x

def marked (S : ℕ → Finset ℕ) (C : ℝ) (w r i : ℕ) :=
  if w ≤ i then (poor S C w r (i-w)).image (fun x => x+2^(i-w+1)*r) else ∅

variable {S : ℕ → Finset ℕ} {C : ℝ} {w r : ℕ}
theorem mark (S : ℕ → Finset ℕ) (C : ℝ) (w r i : ℕ) :
    marked S C w r (i+w)=(poor S C w r i).image (fun x => x+2^(i+1)*r) := by
  simp [marked]

theorem size (u : Fits S) (v : r<2^w) : Fits (marked S C w r) := by
  intro i y p
  unfold marked at p
  split at p
  · obtain ⟨x,t,rfl⟩ := Finset.mem_image.mp p
    have a := Finset.mem_range.mp (u _ (Finset.mem_filter.mp t).1)
    have e := Nat.mul_le_mul_left (2^(i-w+1)) v
    rw [Nat.mul_succ,← pow_add,show i-w+1+w=i+1 by omega] at e
    apply Finset.mem_range.mpr;omega
  simp at p

theorem inject (u : Fits S) {i j : ℕ} (l : i≤j) (x : ℕ) :
    (fiber (marked S C w r) i x (j+w)).card ≤ (fiber S i x j).card := by
  have aux {y} (t : y∈fiber (marked S C w r) i x (j+w)) :
      y%2^(j+1) ∈ fiber S i x j ∧ y=y%2^(j+1)+2^(j+1)*r := by
    obtain ⟨a,f⟩ := Finset.mem_filter.mp t
    rw [mark] at a
    obtain ⟨z,q,rfl⟩ := Finset.mem_image.mp a
    have g := (Finset.mem_filter.mp q).1
    have h := Nat.mod_eq_of_lt (Finset.mem_range.mp (u j g))
    have d := Nat.pow_dvd_pow 2 (by omega : i+1≤j+1)
    rw [← Nat.mod_mod_of_dvd _ d,Nat.add_mul_mod_self_left,h] at f
    rw [Nat.add_mul_mod_self_left,h]
    exact ⟨Finset.mem_filter.mpr ⟨g,f⟩,rfl⟩
  apply Finset.card_le_card_of_injOn (fun y => y%2^(j+1))
  · exact fun _ t => (aux t).1
  intro y t z q e
  exact (aux t).2.trans ((congrArg (fun a => a+2^(j+1)*r) e).trans (aux q).2.symm)


theorem shift (h x w r : ℕ) : fee h x ≤ fee (h+w) (x+2^(h+1)*r)+w := by
  have a := DeepFork.shadow x r (h+1)
  have b := DeepFork.shadow (x+1) r (h+1)
  rw [Nat.add_right_comm x 1] at b
  have j : StripWidths.gap h x ≤ StripWidths.gap (h+w) (x+2^(h+1)*r)+w := by
    unfold StripWidths.gap AdjacentSmall.gap
    rw [show h+w+1=h+1+w by omega,ChargeLanding.splitOdds (x+2^(h+1)*r),
      ChargeLanding.splitOdds (x+2^(h+1)*r+1),a.1,b.1]
    have := StripLiftRisk.oddLe (CrossScale.run (x+2^(h+1)*r) (h+1)) w
    have m := StripLiftRisk.oddLe (CrossScale.run (x+2^(h+1)*r+1) (h+1)) w
    omega
  have e : (StripWidths.gap h x:ℝ) ≤ StripWidths.gap (h+w) (x+2^(h+1)*r)+(w:ℝ) := by exact_mod_cast j
  unfold fee;linarith

theorem paid (u : Fits S) (c : 0≤C) (l : r<2^w) :
    Summable (mass (poor S C w r)) := by
  let A := marked S C w r
  have a : Fits A := size u l
  have h : Summable (mass A) := by
    obtain ⟨D⟩ := ActiveWalk.existsBudget
    let k := (w:ℝ)+C*(1+w)
    apply summable_of_sum_range_le (c:=k*StripWeighted.stock D A 0) (fun i => by unfold mass;positivity)
    intro H
    refine StripWeighted.cap D a (by positivity) ?_ H
    intro i x t N
    have f : w ≤ i := by
      by_contra! p
      simp [A,marked,p.not_ge] at t
    have v : volume S i x N ≤ C*(fee i x+w) := by
      change x∈marked S C w r i at t
      rw [marked,if_pos f] at t
      obtain ⟨y,q,rfl⟩ := Finset.mem_image.mp t
      have b := shift (i-w) y w r
      rw [Nat.sub_add_cancel f] at b
      apply le_trans _ (mul_le_mul_of_nonneg_left b c)
      simpa only [Nat.sub_add_cancel f] using (Finset.mem_filter.mp q).2 N
    let R := (Finset.range N).filter (fun j => i≤j)
    let F := fun j => ((fiber S i x j).card:ℝ)/2^(j-i)
    unfold volume
    rw [← Finset.sum_filter_add_sum_filter_not _ (fun j => j < i+w)]
    have e : 1≤fee i x := by unfold fee;linarith [Nat.cast_nonneg (α:=ℝ) (StripWidths.gap i x)]
    apply le_trans (b:=(w:ℝ)+C*(fee i x+w))
    swap
    ·
      unfold k
      have l := mul_le_mul_of_nonneg_left e (by positivity : 0≤(w:ℝ)+C*w)
      linarith only [l]
    apply add_le_add
    · apply (Finset.sum_le_card_nsmul _ _ (1:ℝ) (fun j e => ?_)).trans
      · rw [nsmul_eq_mul,mul_one]
        have sub : (R.filter fun j => j < i+w) ⊆ Finset.Ico i (i+w) := by
          intro j e
          obtain ⟨g,b⟩ := Finset.mem_filter.mp e
          exact Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp g).2,b⟩
        exact Nat.cast_le.mpr (by simpa using Finset.card_le_card sub)
      · rw [div_le_iff₀ (by positivity),one_mul]
        exact_mod_cast IslandPortRelative.trivialBound a
          (Finset.mem_filter.mp (Finset.mem_filter.mp e).1).2 x
    · let U := R.filter fun j => ¬j < i+w
      have aux (j) (e : j∈U) : i+w≤j := le_of_not_gt (Finset.mem_filter.mp e).2
      have sub : U.image (fun j => j-w) ⊆ R := by
        intro y e
        obtain ⟨j,z,rfl⟩ := Finset.mem_image.mp e
        have := aux j z
        have := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp z).1).1
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),by omega⟩
      have inj : Set.InjOn (fun j : ℕ => j-w) ↑U := by
        intro j p k q eq
        have := aux j p
        have := aux k q
        dsimp at eq;omega
      have y := (Finset.sum_le_sum_of_subset_of_nonneg (f:=F) sub
        (fun j _ _ => by unfold F; positivity)).trans v
      rw [Finset.sum_image inj] at y
      apply le_trans _ y
      apply Finset.sum_le_sum
      intro j e
      have z := aux j e
      have b := inject (C:=C) (w:=w) (r:=r) u (show i≤j-w by omega) x
      rw [Nat.sub_add_cancel (by omega : w≤j)] at b
      unfold F
      apply le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr b) (by positivity))
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_right₀ (by norm_num) (by omega))
  apply (((summable_nat_add_iff w).mpr h).mul_right ((2:ℝ)^w)).congr
  intro n
  unfold A mass
  rw [mark,Finset.card_image_of_injective _ (fun _ _ e => Nat.add_right_cancel e),
      show n+w+1=n+1+w by omega,pow_add]
  field_simp
end
#print axioms paid
end StripScaled
