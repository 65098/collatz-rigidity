import FuseSlice
namespace FuseCover
open Finset Classical FuseFamily FuseShift FuseBlocks FuseTime GateTest
open FuseSieve FuseStatic ResidueImage ResidueBand ResidueHarmonic
noncomputable section
variable {T R B q n k D C M Q m : ℕ} {F : ℕ → Tags}

def admissible (n k M R : ℕ) (F : ℕ → Tags) :=
  ∀ s ∈ band n k M, inBox (F s) R ∧ (F s).Nonempty

def screened (n k D C M Q m : ℕ) (I : Budget) (F : ℕ → Tags) (q : ℕ) (J : Budget) : ℝ :=
  ∑ s ∈ band n k M, ∑ y ∈ (block n k D C (fun _ => 0) Q m s).filter
    (fun y => survives k I y ∧ test (F s) q y J), 1/(y:ℝ)

theorem upper (u : Ready T) (p : 0 < B) (r : FuseWarm.K T+51 ≤ R)
    (d : k*k+k ≤ n) (v : M ≤ k) (l : (B*B+50)*(R*R) ≤ 49*n)
    (t : (0,0) ∈ FuseSchedule.tags k) (f : admissible n k M R F)
    (I J : Budget) (D C Q m q : ℕ) :
    ∃ H ≥ 2, (B:ℝ)*cost n k D C M Q m (fun _ _ => H) ≤
      B*screened n k D C M Q m I F q J + 1028*q*(2*M+2)*((k:ℝ)+1) := by
  obtain ⟨H,b,a⟩ := stabilize n k D C M Q m
  refine ⟨H,b,?_⟩
  let P := fun y => together (FuseSchedule.tags k) k y ∧
      ∀ i ∈ FuseSchedule.tags k, ¬Converges (FuseFamily.map i y)
  let U := fun s => block n k D C (fun _ => 0) Q m s
  have e (s) (S : s ∈ band n k M) :
      (B:ℝ)*(∑ y ∈ (U s).filter P, 1/(y:ℝ)) ≤ B*
        (∑ y ∈ (U s).filter (fun y => survives k I y ∧ test (F s) q y J), 1/(y:ℝ))+1028*q := by
    have g (y) (Y : y ∈ (U s).filter P) : 3^s ≤ 2*y ∧ y < 3^s ∧ ¬Converges y := by
      obtain ⟨Z,_,h⟩ := mem_filter.mp Y
      obtain ⟨x,w,_⟩ := interval d v S Z
      exact ⟨x,w,by simpa [FuseFamily.map] using h _ t⟩
    apply (FuseSlice.line (J:=J) (q:=q) u p r (FuseSlice.room d v S l) (f s S).1 (f s S).2 g).trans
    refine add_le_add (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg ?_
      (fun _ _ _ => by positivity)) (by positivity)) le_rfl
    intro y Y
    obtain ⟨Z,h⟩ := mem_filter.mp Y
    obtain ⟨W,x,z⟩ := mem_filter.mp Z
    refine mem_filter.mpr ⟨W,⟨x,?_⟩,h⟩
    rintro i j ⟨o,w,_⟩
    exact z i j ⟨o,w⟩
  have w := sum_le_sum e
  rw [←mul_sum,sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul] at w
  unfold cost
  rw [a H le_rfl]
  change (B:ℝ)*(∑ y ∈ ((band n k M).biUnion U).filter P, 1/(y:ℝ)) ≤ _
  rw [sum_filter,sum_biUnion (separated d v)]
  simp_rw [←sum_filter]
  apply w.trans
  refine add_le_add le_rfl ?_
  have z : ((band n k M).card:ℝ) ≤ (2*M+2)*((k:ℝ)+1) := by exact_mod_cast width n k M
  linarith only [mul_le_mul_of_nonneg_left z (Nat.cast_nonneg (α:=ℝ) q)]
#print axioms upper
end
end FuseCover
