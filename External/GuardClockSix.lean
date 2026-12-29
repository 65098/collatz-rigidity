-- Lean 4.30.0-rc2. A common residue class eliminates cross-shell endpoint reuse.
import GuardClockThin
namespace GuardClockSix
open GuardClockBands GuardClockMeshCut GuardClockReuse GuardClockShift GuardClockThin
open GuardClockOneBand StripMesh GateTest Filter Classical IslandLadderLog GuardRunStack
open StripClockCost IslandPortTower
noncomputable section

theorem fitsEventually : ∀ᶠ h in atTop, Fits h (h/2) := by
  filter_upwards [ready,eventually_ge_atTop (2^64)] with h p l
  have m : 64≤h.log2 := (Nat.le_log2 (by omega : h≠0)).mpr l
  have u (n : ℕ) (e : 64≤n) : 14*(32768*(n+1))≤2^n := by
    induction n,e using Nat.le_induction with
    | base => decide
    | succ n _ ih => rw [pow_succ];linarith only [ih,Nat.zero_le n]
  exact half p ((u _ m).trans (Nat.log2_self_le (by omega)))

theorem unique {h j y : ℕ} (p : Fits h (h/2)) (q : Fits j (j/2))
    (r : h%6=j%6) (a : touch h (h/2) y) (b : touch j (j/2) y) : h=j := by
  have l := separate (binOf p a) (binOf q b)
  have v := separate (binOf q b) (binOf p a)
  omega

def lane (S : Finset ℕ) (r : ℕ) := S.filter fun i => i%6=r

theorem select (S : Finset ℕ) : ∃ r<6, costOf S ≤ 6*costOf (lane S r) := by
  obtain ⟨r,v,q⟩ := Finset.exists_max_image (Finset.range 6) (fun i => costOf (lane S i))
    ⟨0,by decide⟩
  refine ⟨r,Finset.mem_range.mp v,?_⟩
  have z := Finset.sum_le_sum q
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at z
  norm_num at z
  apply le_trans _ z
  unfold costOf lane
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro i _
  rw [Finset.sum_eq_single_of_mem (i%6) (Finset.mem_range.mpr (Nat.mod_lt _ (by decide)))]
  · simp
  intro j _ e;exact if_neg (Ne.symm e)

def Used (h y : ℕ) := ∃ z, ThinEdge h (h/2) y z ∨ ThinEdge h (h/2) z y

theorem touches {h y : ℕ} (a : Used h y) : touch h (h/2) y := by
  obtain ⟨z,⟨x,v,g,q⟩|⟨x,v,g,q⟩⟩ := a
  · exact ⟨z,.inl ⟨x,v,g.1,q⟩⟩
  exact ⟨z,.inr ⟨x,v,g.1,q⟩⟩

theorem disjoint (bad : ∃ x, 0<x ∧ ¬Converges x) :
    ∃ δ : ℝ, 0<δ ∧ ∀ b : ℕ → ℝ, (∀ h, 0≤b h) → Summable b →
    ∃ K : ℕ, ∀ k≥K, Good k → ∃ S : Finset ℕ, S⊆zone k ∧
      δ≤costOf S ∧ δ*k.sqrt≤S.card ∧
      (∀ h∈S, Fits h (h/2) ∧ 0<rate keep h ∧ ∀ c : Plan h (h/2), b h < expense c) ∧
      ∀ h∈S, ∀ j∈S, ∀ y, Used h y → Used j y → h=j := by
  obtain ⟨δ,p,w⟩ := GuardClockThin.unavoidable bad
  obtain ⟨H,f⟩ := eventually_atTop.mp fitsEventually
  refine ⟨δ/6,by positivity,fun b u s => ?_⟩
  obtain ⟨K,g⟩ := w b u s
  refine ⟨K+H+1,fun k l e => ?_⟩
  obtain ⟨S,v,z,_,t⟩ := g k (by omega) e
  obtain ⟨r,_,a⟩ := select S
  let D := lane S r
  have sub : D⊆S := Finset.filter_subset _ _
  have m : δ/6≤costOf D := by unfold D;linarith
  have fit (i : ℕ) (j : i∈D) : Fits i (i/2) := by
    have := (Finset.mem_Ico.mp (v (sub j))).1
    exact f i (by omega)
  refine ⟨D,sub.trans v,m,?_,fun i j => ⟨fit i j,(t i (sub j)).1,
    (t i (sub j)).2 _ (fit i j)⟩,?_⟩
  · apply (mul_le_mul_of_nonneg_right m (Nat.cast_nonneg _)).trans
    unfold costOf
    rw [Finset.sum_mul]
    apply le_trans _ (by simp : (∑ _i ∈ D, (1:ℝ)) ≤ _)
    apply Finset.sum_le_sum
    intro i h
    have y := (Finset.mem_Ico.mp (v (sub h))).1
    have j := Nat.sqrt_le_sqrt (by omega : k≤ i-1)
    have o : 1≤k.sqrt := Nat.sqrt_le_sqrt (by omega : 1≤k)
    have d : (0:ℝ)<(i-1).sqrt := by exact_mod_cast (by omega : 0<(i-1).sqrt)
    unfold price
    rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ d,one_mul]
    exact_mod_cast j
  intro h i j o y x z
  exact unique (fit h i) (fit j o) ((Finset.mem_filter.mp i).2.trans (Finset.mem_filter.mp o).2.symm)
    (touches x) (touches z)

#print axioms fitsEventually
#print axioms unique
#print axioms disjoint
end
end GuardClockSix
