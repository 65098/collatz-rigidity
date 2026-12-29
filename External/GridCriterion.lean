import GridSpread
namespace GridCriterion
open Finset Classical GateTest GridColumn GridAverage GridSpread
noncomputable section

theorem charge {d N w : ℕ} {f : ℕ → ℕ} (h : ∀ i, f i ≤ w)
    (p : N*w ≤ d*(∑ i ∈ range N, f i))
    (q : N*w ≤ d*(∑ i ∈ range N, (w-f i))) :
    (N*w)^2 ≤ d*spread N f + 2*d*N*(∑ i ∈ range N, f i*(w-f i)) := by
  have e : (∑ i ∈ range N, f i)+(∑ i ∈ range N, (w-f i)) = N*w := by
    rw [←sum_add_distrib]
    simp only [Nat.add_sub_of_le (h _),sum_const,card_range,smul_eq_mul]
  have v := Nat.add_le_add (Nat.mul_le_mul_left (∑ i ∈ range N, (w-f i)) p)
    (Nat.mul_le_mul_left (∑ i ∈ range N, f i) q)
  linarith only [v,congrArg (fun x => x*(N*w)) e,congrArg (fun x => d*x) (GridSpread.split N w f h)]

theorem necessary (bad : ∃ x, 0<x ∧ ¬Converges x) :
    ∃ d L : ℕ, 0<d ∧ ∀ B r N : ℕ, 12304*d ≤ B → L ≤ r → L ≤ N →
      size (B*r) ≤ N → (N*W r)^2 ≤ 2*d*spread N (rows N r) := by
  obtain ⟨T,u⟩ := FuseTime.ready
  obtain ⟨d,L,e⟩ := BoundaryDensity.both bad
  have pos : 0<d := by
    have t := (e (L+1) (by omega)).2
    by_contra! v
    rw [show d=0 by omega,zero_mul] at t
    omega
  obtain ⟨z,k⟩ := exists_nat_gt (FuseWarm.K T+51)
  refine ⟨d,L+z+1,pos,?_⟩
  intro B r N b a c l
  have nw : L ≤ N*W r := (show L ≤ N by omega).trans
    (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
  obtain ⟨q,p⟩ := e _ nw
  rw [(partition N r).1] at p
  rw [(partition N r).2] at q
  have t := charge (fun i => bounded r (N+i)) p q
  have g : FuseCount.line (fun i => N+i) := ⟨N,1,rfl,by simp⟩
  have K := k.le.trans (Nat.cast_le.mpr (show z ≤ r by omega))
  have m := mixed g u (by omega : 0<r) K (by omega : 2 ≤ B) l
  have v := (Nat.mul_le_mul_right _ b).trans m
  unfold rows
  linarith only [t,Nat.mul_le_mul_left N v]

theorem sufficient (small : ∀ d L : ℕ, 0<d → ∃ B r N : ℕ, 12304*d ≤ B ∧ L ≤ r ∧
    L ≤ N ∧ size (B*r) ≤ N ∧ 2*d*spread N (rows N r) < (N*W r)^2) :
    ∀ x, 0<x → Converges x := by
  intro x h
  by_contra f
  obtain ⟨d,L,p,v⟩ := necessary ⟨x,h,f⟩
  obtain ⟨B,r,N,b,a,c,l,g⟩ := small d L p
  exact g.not_ge (v B r N b a c l)
#print axioms sufficient
end
end GridCriterion
