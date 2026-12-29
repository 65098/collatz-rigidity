-- Lean 4.30.0-rc2. Real early prefixes, frozen late labels. No true landing claim.
import IslandPortRatioShadow
import GuardLinkRect
namespace IslandPortRatioReplica
open IslandPortRatioShadow IslandPortRatioChoice IslandPortRatioFork
open GuardLinkRect ForestGateFamily GuardDualTable StripTriGraph StripRectThrough
open ForestLiveRate Finset Classical Clock24 CrossScale
noncomputable section
def early (i a b x : ℕ) := odds x i=a ∧ odds (x+1) i=b ∧ SummitResidue.Bad i x
theorem liftEarly {i a b x y : ℕ} (e : x%2^i=y%2^i) (p : early i a b x) :
    early i a b y := by
  obtain ⟨w,j,l⟩ := inherit e
  refine ⟨j.symm.trans p.1,l.symm.trans p.2.1,?_⟩
  rintro ⟨z,u⟩
  apply p.2.2
  have q := j.trans (u.trans l.symm)
  refine ⟨?_,q⟩
  unfold raw IslandPortRatioProduct.U at w
  rw [q,u,z,sub_self,sub_eq_zero] at w
  exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 3^odds (x+1) i) (by exact_mod_cast w)

theorem bulk (i m : ℕ) (p : 0 < i)
    (l : 8*(1+i.sqrt)*(i+1)^2*m≤2^i) :
    ∃ a b : ℕ, ∃ P : Finset ℕ, m≤P.card ∧ ∀ x∈P, x<2^i ∧ early i a b x := by
  let A := livePool (i-1)
  let B := range (i+1) ×ˢ range (i+1)
  let f := fun x => (odds x i,odds (x+1) i)
  have u : ∀ x∈A, f x∈B := fun x _ => mem_product.mpr
    ⟨mem_range.mpr (Nat.lt_succ_of_le (ForestGateFiber.oddCount ..)),
      mem_range.mpr (Nat.lt_succ_of_le (ForestGateFiber.oddCount ..))⟩
  have g := ForestLiveFloor.bound (i-1)
  unfold GuardSourceTower.mass at g
  rw [Nat.sub_add_cancel p,← mul_div_assoc,le_div_iff₀ (by positivity),one_mul] at g
  have z : 2^i ≤ 8*(1+i.sqrt)*A.card :=
    (show 2^i ≤ 8*(1+(i-1).sqrt)*A.card by exact_mod_cast g).trans
      (by gcongr;omega)
  have k : B.card*m≤A.card := by
    rw [show B.card=(i+1)^2 by simp [B,sq]]
    rw [mul_assoc _ ((i+1)^2)] at l
    exact Nat.le_of_mul_le_mul_left (l.trans z) (by positivity)
  have h0 : ∃ y∈B, m≤(A.filter (fun x => f x=y)).card := by
    by_contra! bad
    have h : A.card < B.card*m := by
      have v : A=B.biUnion (fun y => A.filter (fun x => f x=y)) := by
        ext x; simp only [mem_biUnion,mem_filter]
        exact ⟨fun s => ⟨_,u x s,s,rfl⟩,fun ⟨_,_,s,_⟩ => s⟩
      conv_lhs => rw [v]
      apply card_biUnion_le.trans_lt
      rw [← smul_eq_mul,← sum_const]
      exact sum_lt_sum_of_nonempty (show B.Nonempty from ⟨(0,0),by simp [B]⟩) bad
    omega
  obtain ⟨⟨a,b⟩,_,h⟩ := h0
  refine ⟨a,b,_,h,?_⟩
  intro x r
  obtain ⟨v,e⟩ := mem_filter.mp r
  obtain ⟨w,d⟩ := mem_filter.mp v
  rw [Nat.sub_add_cancel p] at w d
  exact ⟨mem_range.mp w,(Prod.mk.inj e).1,(Prod.mk.inj e).2,d⟩

variable {n : ℕ} {F : Data n} {j r k : Fin (n+1)} {L R : Finset ℕ}
theorem shadow (t : 2^128≤n) (d : Ok F) (w : Box F j r k L R)
    (p : F.h k+9≤F.h r) (q : F.h r+9≤F.h j)
    {z : ℕ} (h : z∈L) {m : ℕ} (b : 0 < I F k)
    (a : 8*(1+(I F k).sqrt)*(I F k+1)^2*m≤2^I F k) :
    ∃ a b : ℕ, ∃ P : Finset ℕ, m≤P.card ∧ ∀ v∈R, Protected n z v ∧
      ∃ (D : Data n) (J M K : Fin (n+1)), Witness F j r k L R D J M K ∧ D.z J=z ∧ D.v K=v ∧
        ∀ x∈P, ∃ y, project D J M K y=code F j r k ∧
          ∀ i∈({J,M,K} : Finset (Fin (n+1))),
            prefixAt y (D.h i)%2^I F k=x ∧ early (I F k) a b (prefixAt y (D.h i)) := by
  obtain ⟨A,B,P,c,u⟩ := bulk _ _ b a
  refine ⟨A,B,P,c,?_⟩
  intro v r0
  obtain ⟨S,E,_,i,_,J,M,K,g,l,s,_⟩ := GuardLinkRect.extend w h r0
  refine ⟨(allCells t d w p q h r0).1,E i,J,M,K,g,l,s,?_⟩
  intro x e
  obtain ⟨_,j0,m0,k0,z0,_⟩ := g
  obtain ⟨x0,x1⟩ := u x e
  have f : I (E i) K=I F k := by unfold I;rw [k0]
  have y := IslandPortRatioShadow.replace (E i) (j:=J) (r:=M) (k:=K)
    (by omega) (by omega) (p:=x) (by rwa [f])
  rw [f] at y
  obtain ⟨h1,h2,h3,h4⟩ := y
  refine ⟨_,h4.trans z0,?_⟩
  intro o e0
  have u0 : prefixAt (swap (I F k) (E i).y x) ((E i).h o)%2^I F k=x := by
    simp only [mem_insert,mem_singleton] at e0
    rcases e0 with rfl|rfl|rfl <;> assumption
  exact ⟨u0,liftEarly ((Nat.mod_eq_of_lt x0).trans u0.symm) x1⟩
#print axioms bulk
#print axioms shadow
end
end IslandPortRatioReplica
