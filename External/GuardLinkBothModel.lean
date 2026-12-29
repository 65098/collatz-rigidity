-- Lean 4.30.0-rc2. A genuine pair coalescence control, without permanent opposite colours.
import GuardLinkBothShield
namespace GuardLinkBothModel
open ForestGateFamily StripNearTest StripPoolShield GuardLinkBothShield
open GuardLinkBothWindow GuardLinkBothClass GuardLinkBothGood Clock24 CrossScale Finset Classical
variable {n B : ℕ}

theorem upper (a : 1000000≤B) {x : ℕ} (h : Good B x) :
    run (x+2^B) B≤2^(91*(B+1)/100) := by
  apply (GuardLinkBothLoss.shell h.1).2.le.trans
  apply (Nat.mul_le_mul (rate a h) (by decide : 3≤2^2)).trans
  rw [←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by unfold width;omega)

theorem diff {i m : ℕ} (h : i∈pairs m) :
    run (X (m+1) i) (m+1)<run (X (m+1) i+1) (m+1) := by
  obtain ⟨p,l,r⟩ := mem_filter.mp h
  have t := (mem_filter.mp p).2
  unfold X
  rw [add_right_comm (2*i)]
  exact (GuardLinkBothLoss.shell l.1).2.trans_le
    ((Nat.pow_le_pow_right (by decide : 0<3) (Nat.succ_le_iff.mpr t)).trans
    (GuardLinkBothLoss.shell r.1).1)

def Model (n B : ℕ) (f : ℕ → ℕ) :=
  (∀ i<N n,∀ x∈ends (f i), x∈shell n) ∧
  (∀ i<N n,∀ j<N n,i≠j → ∀ x∈ends (f i),∀ y∈ends (f j),Shield n x y) ∧
  (∀ i<N n,∀ j<N n,Match B (f i) (f j) ∧ Match B (f i+1) (f j+1)) ∧
  (∀ i<N n,run (f i) B<run (f i+1) B ∧ run (f i+1) B≤2^(91*height n/100)) ∧
  ∀ i<N n,∀ j<N n,∀ t≤B,run (f i) t≠run (f j+1) t

theorem make (a : 2^128≤n) {m : ℕ} (s : height n=m+1+1) :
    ∃ f,Model n (m+1) f := by
  have h : 1000000≤m+1 := by
    have v : n+1≤(n+1)^6 := Nat.le_self_pow (by decide) _
    unfold height at s;omega
  obtain ⟨V,w,c,g⟩ := pick h
  let A := V.image (X (m+1))
  have inj : Function.Injective (X (m+1)) := by intro i j e;unfold X at e;omega
  have t : 2^(90*(height n-1)/1000)<A.card := by
    rw [s,Nat.add_sub_cancel,show A.card=V.card from card_image_of_injective _ inj];exact c
  have p (v) (l : v∈A) : 2^(height n-1)≤v ∧ v+1≤2^height n := by
    obtain ⟨i,I,rfl⟩ := mem_image.mp l
    have := (mem_filter.mp (w I)).2.2.1
    rw [s,Nat.add_sub_cancel,pow_succ 2 (m+1)]
    unfold X;omega
  obtain ⟨f,q,v⟩ := thin a A t p
  have L (i) (I : i<N n) : ∃ k∈V,X (m+1) k=f i := mem_image.mp (q i I).1
  have R (i) (I : i<N n) (j) (J : j<N n) :
      Match (m+1) (f i) (f j) ∧ Match (m+1) (f i+1) (f j+1) := by
    obtain ⟨x,u,e⟩ := L i I
    obtain ⟨y,b,r⟩ := L j J
    rw [←e,←r];exact joint h (w u) (w b) (g x u y b)
  have D (i) (I : i<N n) :
      run (f i) (m+1)<run (f i+1) (m+1) ∧ run (f i+1) (m+1)≤2^(91*height n/100) := by
    obtain ⟨x,u,e⟩ := L i I
    rw [←e,s]
    refine ⟨diff (w u),?_⟩
    unfold X
    rw [add_right_comm (2*x)]
    exact upper h (mem_filter.mp (w u)).2.2
  refine ⟨f,fun i I => (q i I).2,v,R,D,?_⟩
  intro i I j J d b e
  have y : run (f i) (m+1)=run (f j+1) (m+1) := by
    rw [show m+1=d+(m+1-d) by omega,shifted,e,shifted (f j+1)]
  exact (D i I).1.ne (y.trans (R i I j J).2.1.symm)

theorem many (a : 2^128≤n) : ∃ f,Model n (height n-1) f := by
  have := (StripPoolRates.room a).1
  simpa only [show height n-2+1=height n-1 by omega] using
    make a (m:=height n-2) (by omega)
#print axioms many
end GuardLinkBothModel
