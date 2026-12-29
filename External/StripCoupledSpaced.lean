-- Lean 4.30.0-rc2. Independent finite control on original adjacent sources.
import StripCoupledEscape
namespace StripCoupledSpaced
open Clock24 CrossScale GateTest FloorVisits Finset Classical StripPrice GuardClockTail
noncomputable section
variable {j x y u v a b t m n i : ℕ}

open StripCoupledWide StripCoupledGroup StripCoupledDelay StripCoupledEscape
variable {V S : Finset ℕ}
def Spaced (j : ℕ) (V : Finset ℕ) :=
  ∀ i∈V,∀ t∈V,i<t → X j i+1+2^(200*j)<X j t

theorem spaced (p : 2^48≤j) (o : ∀ i∈V,∀ t∈V,i%2^(197*j)=t%2^(197*j)) :
    Spaced j V := by
  intro i I t T h
  have A := Nat.mod_add_div i (2^(197*j))
  rw [o i I t T] at A
  have B := Nat.mod_add_div t (2^(197*j))
  have g : i/2^(197*j)<t/2^(197*j) := by
    by_contra! u
    have := Nat.mul_le_mul_left (2^(197*j)) u;omega
  have u := Nat.mul_le_mul_left (2^(197*j)) (Nat.succ_le_of_lt g)
  rw [Nat.mul_succ] at u
  have z := Nat.mul_le_mul_left (2^(4*j)) (show i+2^(197*j)≤t by omega)
  rw [mul_add,←pow_add] at z
  have e := Nat.pow_le_pow_right (by decide : 0<2) (show 200*j+1≤4*j+197*j by omega)
  rw [pow_succ] at e
  have := Nat.pow_lt_pow_right (by decide : 1<2) (by omega : 0<200*j)
  unfold X;omega

theorem trim (p : 2^48≤j) (s : V⊆pool j) (h : 2^(8071*j)<V.card)
    (w : ∀ i∈V,∀ k∈V,i/2^(8276*j)=k/2^(8276*j))
    (o : ∀ i∈V,∀ t∈V,i%2^(197*j)=t%2^(197*j)) :
    ∃ S⊆V,2^(7*j)<S.card ∧ delay j S := by
  have r : Fintype.card (Fin (2^(8064*j)))*2^(7*j)<V.card := by
    rw [Fintype.card_fin,←pow_add,show 8064*j+7*j=8071*j by omega]
    exact h
  obtain ⟨S,f,q,b⟩ := pick (fun i => StripCoupledDual.bit (8064*j) (i/2^(197*j))) r
  refine ⟨S,f,q,?_⟩
  intro i I t T ne a l m g n v e
  apply ne (unique p (s (f I)) (s (f T)) (w _ (f I) _ (f T)) _ l g v e)
  have k : (i/2^(197*j))%2^(8064*j)=(t/2^(197*j))%2^(8064*j) := congrArg Fin.val (b i I t T)
  rw [show 8261*j=197*j+8064*j by omega,pow_add,Nat.mod_mul,Nat.mod_mul,o i (f I) t (f T),k]

theorem model (p : 2^48≤j) :
    ∃ V⊆pool j,2^(8071*j)<V.card ∧ Spaced j V ∧ Common j (31720*j) V ∧ Avoid j V ∧ Late j V ∧
      (∃ U⊆V,2^(3385*j)<U.card ∧ Common j (36400*j) U) ∧
      ∃ S⊆V,2^(7*j)<S.card ∧ delay j S ∧
      ∀ L R : ℕ,∃ u,R<u ∧ Long j L (2^(40000*j)*u) V S := by
  obtain ⟨W,g,l,c,a,r,w⟩ := many p
  have t : Fintype.card (Fin (2^(197*j)))*2^(8071*j)<W.card := by
    rw [Fintype.card_fin,←pow_add,show 197*j+8071*j=8268*j by omega]
    exact l
  obtain ⟨V,x,v,f⟩ := pick (StripCoupledDual.bit (197*j)) t
  have o (i) (I : i∈V) (k) (K : k∈V) : i%2^(197*j)=k%2^(197*j) := congrArg Fin.val (f i I k K)
  have p0 (i) (I : i∈V) (k) (K : k∈V) := w i (x I) k (x K)
  have s := x.trans g
  have A : Avoid j V := fun _ I _ K => a _ (x I) _ (x K)
  have C : Common j (31720*j) V := by
    intro a u
    obtain ⟨l,d,z,b,q⟩ := c a u
    exact ⟨l,d,z,b,fun i I => q i (x I)⟩
  obtain ⟨S,d,q,y⟩ := trim p s v p0 o
  exact ⟨V,s,v,spaced p o,C,A,late p s,StripCoupledNested.budget p s (by rw [show 4686*j+3385*j=8071*j by omega];exact v) C p0,
    S,d,q,y,shift p s C (card_pos.mp ((Nat.two_pow_pos _).trans v)) A d y⟩
#print axioms spaced
#print axioms model
end
end StripCoupledSpaced
