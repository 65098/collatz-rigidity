-- Lean 4.30.0-rc2. Charge every nonpivot occurrence to a low landing and a local shift.
import GuardLinkDelta
namespace GuardLinkTotal
open GuardDualTable GuardLinkFan GuardLinkSuffix GuardLinkPivot StripGateBridge
open StripBucketJoint StripTriStamp StripTriGraph Finset Classical
noncomputable section
variable {n : ℕ} {F : Data n} {j r k : Fin (n+1)} {L R : Finset ℕ} {z v w : ℕ}
theorem upstream {P Q : Port n} (a : 5000≤n) (l : F.h k<F.h r)
    (g : Chosen F j r k L R z v P) (f : Chosen F j r k L R z w Q)
    {x y} (t : x∈P.S) (u : y∈Q.S) (e : low P x=low Q y) : mid P x=mid Q y := by
  obtain ⟨A,K,M,T,U⟩ := labels g t
  obtain ⟨B,J,N,V,W⟩ := labels f u
  have H := (recoverEq a A B (K.trans J.symm) (T.trans V.symm)).mp (.inr e)
  have s := overlap a A (show (P.D x).h P.c<(P.D x).h P.b by omega)
  have b := overlap a B (show (Q.D y).h Q.c<(Q.D y).h Q.b by omega)
  rw [M,K,H] at s
  rw [N,J] at b
  obtain ⟨I,_,m,_,C,_⟩ := g.2.2.1
  obtain ⟨O,_,o,_,D,_⟩ := f.2.2.1
  let d := F.h r-F.h k
  let E := 2^(precision n-d)
  have p : hi (P.D P.i) P.b/E=hi (P.D x) P.b/E :=
    constant a g.1.1.1.1 g.2.1 t P.b (d:=d)
      (by have := (A.2 P.c).1.1;unfold d GuardPackShape.base;omega)
  have q : hi (Q.D Q.i) Q.b/E=hi (Q.D y) Q.b/E :=
    constant a f.1.1.1.1 f.2.1 u Q.b (d:=d)
      (by have := (A.2 P.c).1.1;unfold d GuardPackShape.base;omega)
  have c : hi (P.D P.i) P.b=hi (Q.D Q.i) Q.b := congrArg Prod.snd (C.trans D.symm)
  rw [c,q] at p
  apply (determine a A B (M.trans N.symm) (U.trans W.symm) _).1
  exact (Nat.mod_add_div _ E).symm.trans ((congrArg₂ Nat.add (s.trans b.symm)
    (congrArg (E * ·) p.symm)).trans (Nat.mod_add_div _ E))
theorem charge (a : 5000≤n) (l : F.h k<F.h r)
    {D : ℕ → Port n} (h : ∀ v∈R, Chosen F j r k L R z v (D v))
    {Y : Finset ℕ} {J : ℕ → Finset ℤ}
    (cover : ∀ v∈R, ∀ i∈(D v).S, i≠(D v).i →
      low (D v) i∈Y ∧ shift (F.h r-F.h k) (D v) i∈J (low (D v) i)) :
    R.card*(N n-1) ≤ ∑ y∈Y,(J y).card := by
  let rows := fun v => (D v).S.erase (D v).i
  have b : R.card*(N n-1)≤(R.sigma rows).card := by
    rw [card_sigma,←smul_eq_mul,←sum_const]
    exact sum_le_sum fun v u => (GuardLinkFan.size (h v u)).trans card_image_le
  apply b.trans
  rw [←card_sigma]
  apply card_le_card_of_injOn (fun p => ⟨low (D p.1) p.2,shift (F.h r-F.h k) (D p.1) p.2⟩)
  · rintro ⟨v,x⟩ s
    obtain ⟨m,r⟩ := mem_sigma.mp s
    exact mem_sigma.mpr (cover v m x (mem_erase.mp r).2 (mem_erase.mp r).1)
  rintro ⟨v,x⟩ s ⟨w,y⟩ t e
  obtain ⟨m,r⟩ := mem_sigma.mp s
  obtain ⟨p,q⟩ := mem_sigma.mp t
  have A := (mem_erase.mp r).2
  have B := (mem_erase.mp q).2
  have E : low (D v) x=low (D w) y := congrArg Sigma.fst e
  have H := upstream a l (h v m) (h w p) A B E
  have eq : v=w := (decode a l (h v m) (h w p) A B H (congrArg (fun p : Σ _ : ℕ, ℤ => p.2) e)).mp E
  subst w
  have inj := (ForestCoreSync.matching (h v m).1.1.1.1.1.1.1.1 (D v).b (D v).b).1
  rw [show x=y from inj A B H]
#print axioms upstream
#print axioms charge
end
end GuardLinkTotal
