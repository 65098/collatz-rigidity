import ResidueImage
namespace ResidueHarmonic
open Finset Classical NearLanding ResidueLoad ResidueBand ResidueBudget ResidueImage
noncomputable section
variable {k n D C M Q m : ℕ} {J : ℕ → ℕ}

def mass (n k D C : ℕ) (J : ℕ → ℕ) (M Q m : ℕ) : ℝ :=
  ∑ y ∈ pool n k D C J M Q m, 1/(y:ℝ)

theorem separated (d : k*k+k ≤ n) (v : M ≤ k) :
    Set.PairwiseDisjoint (↑(band n k M) : Set ℕ) (block n k D C J Q m) := by
    intro s S t T e
    apply disjoint_left.mpr
    intro y l u
    obtain ⟨g,h,_⟩ := interval d v S l
    obtain ⟨p,q,_⟩ := interval d v T u
    exact e (ResidueDecode.unique g h p q)

theorem compare (d : k*k+k ≤ n) (v : M ≤ k) :
    support (clean n k D C J) n k M Q m ≤ mass n k D C J M Q m := by
  unfold mass pool support
  rw [sum_biUnion (separated d v)]
  apply sum_le_sum
  intro s S
  have c : (block n k D C J Q m s).card =
      (ResidueClip.kept (clean n k D C J) (cuts n k) Q m s).card := by
    apply card_image_of_injective
    intro x y e
    exact ZMod.val_injective _ e
  unfold ResidueClip.size
  rw [←c,←mul_one ((block n k D C J Q m s).card:ℝ),mul_div_assoc,←nsmul_eq_mul,←sum_const]
  apply sum_le_sum
  intro y Y
  obtain ⟨l,h,_⟩ := interval d v S Y
  have w : 0 < 3^s := by positivity
  have p : 0 < y := by omega
  apply one_div_le_one_div_of_le (by positivity)
  exact_mod_cast h.le

theorem finite (d : k*k+k ≤ n) (v : n ≤ 2*(k*k)) (p : 0 < k)
    (u : M ≤ k) (q : 32*C ≤ k) (g : Good (16*C+1) M Q m)
    (h : 4*((16*C+1:ℕ):ℝ)*3^m*mass n k D C J M Q m < (k:ℝ)+1) :
    ∃ b ∈ cuts n k, 8*C*(FluxRemainder.rest n k (J b) b D C).card < 2^b := by
  by_contra! f
  apply h.not_ge
  apply le_trans _ (mul_le_mul_of_nonneg_left (compare d u) (by positivity))
  apply extract (bounded n k D C J) d v p g
  intro b B
  have t := (mem_Icc.mp B).1
  exact trimLower q (by omega) (f b B)

def Bound := ∀ D C L : ℕ, ∃ M Q m n k : ℕ, Good (16*C+1) M Q m ∧
  L < k ∧ M ≤ k ∧ 225*(16*C+1) ≤ k ∧ k*k+k ≤ n ∧ n ≤ 2*(k*k) ∧
  ∃ J : ℕ → ℕ, 4*((16*C+1:ℕ):ℝ)*3^m*mass n k D C J M Q m < (k:ℝ)+1

theorem sufficient (h : Bound) : FluxRemainder.Bound := by
  intro D C L
  obtain ⟨M,Q,m,n,k,g,l,u,q,d,v,J,f⟩ := h D C L
  obtain ⟨b,B,r⟩ := finite d v (by omega) u (by omega) g f
  have t := (mem_Icc.mp B).1
  exact ⟨n,k,l,d,b,B,by omega,J b,r⟩

theorem empty (h : ∀ x, 0 < x → GateTest.Converges x) (n k D C M Q m : ℕ)
    (d : k*k+k ≤ n) (u : M ≤ k) :
    ∃ J : ℕ, pool n k D C (fun _ => J) M Q m = ∅ := by
  obtain ⟨J,_,g⟩ := FluxHeight.finiteHeight (2^(100*n+1))
  refine ⟨J,eq_empty_of_forall_notMem ?_⟩
  intro y Y
  obtain ⟨s,S,Z⟩ := mem_biUnion.mp Y
  obtain ⟨l,_,b,B,a,e⟩ := interval d u S Z
  have j := (mem_Icc.mp B).2
  have p : 0 < 3^s := by positivity
  exact e (g _ (a.trans (Nat.pow_le_pow_right (by decide) (by omega))) (h _ (by omega)))

theorem criterion : Bound ↔ ∀ x, 0 < x → GateTest.Converges x := by
  refine ⟨fun h => FluxRemainder.criterion.mp (sufficient h),?_⟩
  intro h D C L
  obtain ⟨m,g⟩ := ResidueBudget.choose (16*C+1) (by omega)
  let M := 800*(16*C+1)
  let Q := 8*(16*C+1)*(2*M+2)
  let k := L+M+1
  let n := k*k+k
  have p : 0 < k := by unfold k;omega
  have u : M ≤ k := by unfold k;omega
  obtain ⟨J,w⟩ := empty h n k D C M Q m le_rfl u
  have a := Nat.le_mul_of_pos_right k p
  refine ⟨M,Q,m,n,k,g,by unfold k;omega,u,by unfold M at u;omega,le_rfl,
    by rw [two_mul];exact Nat.add_le_add_left a _,fun _ => J,?_⟩
  unfold mass
  rw [w,sum_empty,mul_zero]
  positivity
#print axioms criterion
end
end ResidueHarmonic
