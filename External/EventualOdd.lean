import ShellFloorDensity
import EventualCore

/-! A density bound for eventually invariant subsets of a permanent floor.
The asymptotic density is supplied explicitly since it must include the
finite correction at edges below the invariance threshold. -/
namespace EventualOdd
open Finset Filter Topology FloorLaw CrossScale Q3ShellCount MinOrdinary
open ShellFloorDensity (row band disjoint cost_nonneg)
open PeriodPropagation ShellInput
open scoped Classical
variable {P : ℕ → Prop} {h H L : ℕ} {c : ℝ}

theorem split (h : ℕ) (a : ∀ x ≥ 2^h, P (T x) ↔ P x) :
    ((box (h+1)).filter P).card ≤ ((box h).filter P).card +
      (TimedPrefix.initial (fun x => ¬ready x) (2^(h+2))).card +
      ((box (h+1)).filter (fun x => x%2=1 ∧ P x ∧ ready x)).card := by
  let E := ((box h).filter P).image (fun x => 2*x)
  let F := TimedPrefix.initial (fun x => ¬ready x) (2^(h+2))
  let G := (box (h+1)).filter (fun x => x%2=1 ∧ P x ∧ ready x)
  have u : (box (h+1)).filter P ⊆ E ∪ F ∪ G := by
    intro x hx
    obtain ⟨b,p⟩ := mem_filter.mp hx
    obtain ⟨l,r⟩ := mem_Ico.mp b
    by_cases e : x%2=0
    · apply mem_union_left
      apply mem_union_left
      apply mem_image.mpr
      have q := (a x ((Nat.pow_le_pow_right (by decide) (Nat.le_succ h)).trans l)).mpr p
      rw [T,if_pos e] at q
      rw [pow_succ'] at l r
      exact ⟨x/2,mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,q⟩,by omega⟩
    by_cases v : ready x
    · exact mem_union_right _ (mem_filter.mpr ⟨b,by omega,p,v⟩)
    apply mem_union_left
    apply mem_union_right
    exact ShellFloorOdd.initial ((Nat.two_pow_pos _).trans_le l) r v
  exact (card_le_card u).trans ((card_union_le ..).trans (Nat.add_le_add_right
    ((card_union_le ..).trans (Nat.add_le_add_right card_image_le _)) _))

theorem lower (a : ∀ᶠ x in atTop, P (T x) ↔ P x)
    (d : Tendsto (freq P) atTop (𝓝 c)) (p : 0 < c) :
    ∀ᶠ h in atTop, c / 3 ≤
      ((((box h).filter (fun x => x%2=1 ∧ P x ∧ ready x)).card : ℝ) / 2^h) := by
  have u : Tendsto (fun h : ℕ => (2:ℕ)^(h+2)) atTop atTop :=
    tendsto_atTop.2 (fun n => (eventually_ge_atTop n).mono fun h e =>
      (show n ≤ h+2 by omega).trans Nat.lt_two_pow_self.le)
  have w := MinDensity.joint
  unfold TimedPrefix.sparse at w
  have t := ((d.comp (tendsto_add_atTop_nat 1)).sub (d.div_const 2)).sub
    ((w.comp u).const_mul 2)
  obtain ⟨K,r⟩ := eventually_atTop.1 (t.eventually
    (lt_mem_nhds (show c / 3 < c-c/2-2*0 by linarith)))
  obtain ⟨N,E⟩ := eventually_atTop.mp a
  filter_upwards [eventually_ge_atTop (K+N+1)] with h hh
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 1≤h by omega)
  rw [Nat.add_comm 1 j]
  apply (r j (by omega)).le.trans
  simp only [Function.comp_apply,freq]
  push_cast
  have d := Nat.cast_le (α:=ℝ) |>.mpr (split (P:=P) j (fun x v => E x (le_trans (by omega : N≤j) (Nat.lt_two_pow_self.le.trans v))))
  push_cast at d
  rw [pow_add (2:ℝ) j 2,pow_succ (2:ℝ) j]
  field_simp
  linarith only [d]

theorem shell (a : c / 3 ≤ ((row P h).card:ℝ) / 2^h) :
    c / 6 ≤ ∑ b ∈ row P h, (1:ℝ)/b := by
  apply le_trans (b := ∑ _b ∈ row P h, (1:ℝ)/2^(h+1))
  · rw [sum_const, nsmul_eq_mul, mul_one_div, pow_succ, div_mul_eq_div_div]
    linarith
  apply sum_le_sum
  intro b hb
  have v := mem_Ico.mp (mem_filter.mp hb).1
  have p : 0 < b := lt_of_lt_of_le (by positivity) v.1
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast v.2.le)

theorem disjoint (P : ℕ → Prop) (H : ℕ) :
    Set.PairwiseDisjoint (↑(Ico H (100*H)) : Set ℕ) (row P) := by
  have aux {i j : ℕ} (l : i<j) : Disjoint (row P i) (row P j) := by
    apply disjoint_left.mpr
    intro b hb hc
    exact (mem_Ico.mp (mem_filter.mp hb).1).2.not_ge
      ((Nat.pow_le_pow_right (by decide : 0<2) l).trans (mem_Ico.mp (mem_filter.mp hc).1).1)
  intro i _ j _ ne
  exact (lt_or_gt_of_ne ne).elim aux (fun l => (aux l).symm)

theorem collect (a : ∀ h ≥ H, c / 3 ≤ ((row P h).card:ℝ) / 2^h) :
    (99:ℝ)*H*(c / 6) ≤ ∑ b ∈ band P H, (1:ℝ)/b := by
  rw [band, sum_biUnion (disjoint P H)]
  have w : ((Ico H (100*H)).card:ℝ) = 99*H := by
    rw [Nat.card_Ico, show 100*H-H=99*H by omega]
    push_cast
    rfl
  rw [←w,←nsmul_eq_mul,←sum_const]
  exact sum_le_sum fun h hh => shell (a h (mem_Ico.mp hh).1)

theorem members (p : ∀ x, 0<x → P x → ∀ i, 2^L ≤ run x i) :
    ∀ b ∈ band P H, b%2=1 ∧ b<2^(100*H) ∧ ready b ∧ ∀ i, 2^L ≤ run b i := by
  intro b hb
  obtain ⟨h,hh,u⟩ := mem_biUnion.mp hb
  obtain ⟨r,o,q,v⟩ := mem_filter.mp u
  refine ⟨o,(mem_Ico.mp r).2.trans_le (Nat.pow_le_pow_right (by decide) (mem_Ico.mp hh).2),v,?_⟩
  exact p b (by omega) q

theorem estimate (l : 64 ≤ L) (p : ∀ x, 0<x → P x → ∀ i, 2^L ≤ run x i) (u : 1 ≤ H)
    (q : ∀ h ≥ H, c / 3 ≤ ((row P h).card:ℝ) / 2^h) :
    saved * c ≤ 15 * cost L := by
  have z := (mul_le_mul_of_nonneg_left (collect q) saved_pos.le).trans
    (ShellFloorBand.total (H:=100*H) l (members p))
  have e : ((241*(100*H)/100+1:ℕ):ℝ) ≤ 242*H := by
    exact_mod_cast (show 241*(100*H)/100+1 ≤ 242*H by omega)
  have v := z.trans (mul_le_mul_of_nonneg_right e (cost_nonneg L))
  have r : 0 < (H:ℝ) := by exact_mod_cast (show 0 < H from u)
  apply le_of_mul_le_mul_left _ r
  linarith only [v,mul_nonneg r.le (cost_nonneg L)]

theorem total (l : 64 ≤ L) (a : ∀ᶠ x in atTop, P (T x) ↔ P x)
    (d : Tendsto (ScaleCount.ratio P) atTop (𝓝 c)) (p : ∀ x, 0<x → P x → ∀ i, 2^L ≤ run x i) :
    saved * c ≤ 15 * cost L := by
  rcases le_or_gt (c) 0 with e|e
  · exact (mul_nonpos_of_nonneg_of_nonpos saved_pos.le e).trans
      (mul_nonneg (by norm_num) (cost_nonneg L))
  obtain ⟨H, q⟩ := eventually_atTop.mp (lower a (EventualCore.shell d) e)
  exact estimate l p (H:=H+1) (by omega) (fun h v => q h (by omega))

#print axioms lower
#print axioms collect
#print axioms total
end EventualOdd
