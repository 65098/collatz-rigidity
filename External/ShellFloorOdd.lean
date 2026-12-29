import FloorLaw

/-! A positive-density invariant set has a positive density of odd
ready sources on every sufficiently high dyadic shell. -/
namespace ShellFloorOdd
open Finset Classical Filter Topology FloorLaw CrossScale Q3ShellCount MinOrdinary
variable {P : ℕ → Prop}

theorem initial {Q : ℕ → Prop} {N x : ℕ} (p : 1≤x) (u : x<N) (v : Q x) :
    x ∈ TimedPrefix.initial Q N := mem_filter.mpr ⟨mem_Ico.mpr ⟨p,u⟩,v⟩

theorem split (a : ∀ x, P (T x) ↔ P x) (h : ℕ) :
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
      have q := (a x).mpr p
      rw [T,if_pos e] at q
      rw [pow_succ'] at l r
      exact ⟨x/2,mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,q⟩,by omega⟩
    by_cases v : ready x
    · exact mem_union_right _ (mem_filter.mpr ⟨b,by omega,p,v⟩)
    apply mem_union_left
    apply mem_union_right
    exact initial ((Nat.two_pow_pos _).trans_le l) r v
  exact (card_le_card u).trans ((card_union_le ..).trans (Nat.add_le_add_right
    ((card_union_le ..).trans (Nat.add_le_add_right card_image_le _)) _))

theorem lower (a : ∀ x, P (T x) ↔ P x) (p : 0 < density P) :
    ∀ᶠ h in atTop, density P / 3 ≤
      ((((box h).filter (fun x => x%2=1 ∧ P x ∧ ready x)).card : ℝ) / 2^h) := by
  have u : Tendsto (fun h : ℕ => (2:ℕ)^(h+2)) atTop atTop :=
    tendsto_atTop.2 (fun n => (eventually_ge_atTop n).mono fun h e =>
      (show n ≤ h+2 by omega).trans Nat.lt_two_pow_self.le)
  have w := MinDensity.joint
  unfold TimedPrefix.sparse at w
  have t := (((law a).comp (tendsto_add_atTop_nat 1)).sub ((law a).div_const 2)).sub
    ((w.comp u).const_mul 2)
  obtain ⟨K,r⟩ := eventually_atTop.1 (t.eventually
    (lt_mem_nhds (show density P / 3 < density P-density P/2-2*0 by linarith)))
  filter_upwards [eventually_ge_atTop (K+1)] with h hh
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 1≤h by omega)
  rw [Nat.add_comm 1 j]
  apply (r j (by omega)).le.trans
  simp only [Function.comp_apply,freq]
  push_cast
  have d := Nat.cast_le (α:=ℝ) |>.mpr (split a j)
  push_cast at d
  rw [pow_add (2:ℝ) j 2,pow_succ (2:ℝ) j]
  field_simp
  linarith only [d]

end ShellFloorOdd
#print axioms ShellFloorOdd.lower
