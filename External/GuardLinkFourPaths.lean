-- Lean 4.30.0-rc2. One expensive fiber, two synchronised arms, opposite outcomes.
import GuardLinkCohort
namespace GuardLinkFourPaths
open GuardDualTable GuardLinkFan GuardLinkSuffix GuardLinkRestart GuardLinkTwinKeys
open GuardLinkCollapse GuardLinkCohort GuardLinkCost GuardLinkMean Finset Classical
noncomputable section
variable {n : ℕ} {F : Data n} {j r k : Fin (n+1)} {L R B : Finset ℕ} {z : ℕ}
variable {D : ℕ → Port n} {i : ℕ → ℕ} {V : Finset ℕ}
theorem restrict {d c : ℕ} {W : Finset ℕ} (p : Sync d c D i V) (e : W⊆V) : Sync d c D i W := by
  obtain ⟨t,b,u,l,g,s⟩ := p
  exact ⟨t,b,u,l,fun v q => g v (e q),fun v q w r => s v (e q) w (e r)⟩
theorem both (a : 2^128≤n) (l : F.h k<F.h r) (h : ∀ v∈V, Chosen F j r k L B z v (D v))
    {y} (s : ∀ v∈V, i v∈(D v).S ∧ low (D v) (i v)=y) {m : ℕ}
    (p : cost n^2*m<V.card) :
    ∃ W⊆V, m<W.card ∧ Sync (depth n (F.h k)) 0 D i W ∧ Sync (depth n (F.h k)) 1 D i W := by
  rw [pow_two,mul_assoc] at p
  obtain ⟨U,u,b,c⟩ := GuardLinkCohort.extract a l h s (c:=0) (by decide) p
  obtain ⟨W,w,d,e⟩ := GuardLinkCohort.extract (V:=U) (i:=i) (y:=y) a l
    (fun v q => h v (u q)) (fun v q => s v (u q)) (c:=1) (by decide) b
  exact ⟨W,w.trans u,d,restrict c w,e⟩
theorem forced (a : 2^128≤n) (l : F.h k<F.h r) (d : Ok F)
    (h : ∀ v∈R, Chosen F j r k L B z v (D v)) {C q m : ℕ}
    (p : 1<N n) (u : (used R D).card≤C*(N n-1)) (b : C*(q+cost n^2*m)<R.card) :
    ∃ y∈used R D, ∃ V⊆R,m<V.card ∧ ∃ i : ℕ → ℕ,
    (∀ v∈V, i v∈(D v).S ∧ i v≠(D v).i ∧ low (D v) (i v)=y ∧
      q<(nearby F r k D R v).card ∧
      ∀ f, GuardLinkPacked.cluster n (F.h k) f → q<GuardLinkPacked.fee F r k (src (D v)) f) ∧
    Sync (depth n (F.h k)) 0 D i V ∧ Sync (depth n (F.h k)) 1 D i V := by
  obtain ⟨y,t,U,e,w,o,_⟩ := GuardLinkCluster.forced a l d h p u b
  choose! i H using fun v r => (o v r).1
  obtain ⟨V,s0,e0,f,g⟩ := both (V:=U) (i:=i) (y:=y) a l (fun v r => h v (e r))
    (fun v r => ⟨(H v r).1,(H v r).2.2⟩) w
  exact ⟨y,t,V,s0.trans e,e0,i,fun v r =>
    ⟨(H v (s0 r)).1,(H v (s0 r)).2.1,(H v (s0 r)).2.2,(o v (s0 r)).2⟩,f,g⟩
#print axioms forced
end
end GuardLinkFourPaths
