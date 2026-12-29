-- Lean 4.30.0-rc2. Independent module.
import StripCentralTune
namespace StripCentralFan
open Erdos1135 Erdos1135.ND.PositiveDensity
open NDGeom2ShiftedWideSymmetricRootSideUniformFloorState
open StripPoolExtend Clock24 FloorVisits CrossScale Finset GateTest
noncomputable section
local notation "State" => NDGeom2ShiftedWideSymmetricRootSideUniformFloorState
variable {b n r y z k q e t A : ℕ}

open StripCentralBlock StripCentralSeed StripCentralExact StripCentralJoin StripCentralRate StripCentralTune
open Classical
variable {x P l v m d j : ℕ} {S : Finset ℕ}
def Fans (P z A j : ℕ) (S : Finset ℕ) :=
  ∀ y∈S,∃ t≤j,Rise P z y A t

theorem bigger (r : Rise P z x A t) (a : 0<A) : 2*z≤x := by
  have w : 0<t := by
    by_contra! c
    have d := r.2.2.2.1
    rw [Nat.eq_zero_of_le_zero c,odds] at d;omega
  simpa [run] using r.2.2.2.2.1 0 w

theorem layer (h : 1≤P) (p : 0<z) (a : 0<A) (f : Fans P z A j S) :
    ∃ V : Finset ℕ,V.card=S.card*2 ∧ Fans P z (A+1) (j+(P+11)) V := by
  have u (i : ℕ) (y : ℕ) (Y : y∈S) :
      ∃ x t,Rise P y x 1 t ∧ P+4+i≤t ∧ t≤P+4+i+3 ∧ 2*y≤x ∧ 3*x+1=2^t*y := by
    obtain ⟨_,_,r⟩ := f y Y
    have := bigger r a
    exact liftOdd (by omega) r.1 h (by omega)
  choose! X T r lo hi _ e using u
  have odd (y) (Y : y∈S) : Odd y := by
    obtain ⟨_,_,w⟩ := f y Y
    exact Nat.odd_iff.mpr w.2.1
  have eq (i j y w : ℕ) (Y : y∈S) (W : w∈S) (E : X i y=X j w) :
      T i y=T j w ∧ y=w :=
    Tao.two_pow_mul_odd_cancel (odd y Y) (odd w W)
      (by rw [←e i y Y,←e j w W,E])
  have inj (i : ℕ) : Set.InjOn (X i) S := fun y Y w W g => (eq i i y w Y W g).2
  have dis : Disjoint (S.image (X 0)) (S.image (X 4)) := by
    apply disjoint_left.mpr
    intro v V U
    obtain ⟨y,Y,b⟩ := mem_image.mp V
    obtain ⟨w,W,c⟩ := mem_image.mp U
    have := (eq 0 4 y w Y W (b.trans c.symm)).1
    have := hi 0 y Y
    have := lo 4 w W
    omega
  refine ⟨S.image (X 0) ∪ S.image (X 4),by
    rw [card_union_of_disjoint dis,card_image_of_injOn (inj 0),card_image_of_injOn (inj 4),mul_two],?_⟩
  intro x Q
  have w : ∃ i≤4,∃ y∈S,X i y=x := by
    rcases mem_union.mp Q with b|b
    · exact ⟨0,by decide,mem_image.mp b⟩
    exact ⟨4,by decide,mem_image.mp b⟩
  obtain ⟨i,I,y,Y,rfl⟩ := w
  obtain ⟨t,H,g⟩ := f y Y
  have := bigger g a
  have k := compose g (r i y Y) (by omega)
  have := hi i y Y
  rw [add_comm 1 A] at k
  exact ⟨_,by omega,k⟩

theorem spread (h : 1≤P) (p : 0<z) (a : 0<A) (s : Rise P z x A t) (m : ℕ) :
    ∃ V : Finset ℕ,V.card=2^m ∧ Fans P z (A+m) (t+m*(P+11)) V := by
  induction m with
  | zero => exact ⟨{x},by simp,by simpa [Fans] using (show ∃ j≤t,Rise P z x A j from ⟨_,le_rfl,s⟩)⟩
  | succ m ih =>
    obtain ⟨V,c,g⟩ := ih
    obtain ⟨W,d,f⟩ := layer h p (by omega) g
    exact ⟨W,by rw [d,c,pow_succ],by simpa only [Nat.succ_mul,add_assoc] using f⟩

theorem equalize (h : 1≤P) (p : 0<z) (a : 0<A) (f : Fans P z A j S)
    (r : j+P+4≤k) :
    ∃ V : Finset ℕ,V.card=S.card ∧ ∀ x∈V,∃ t,Rise P z x (A+1) t ∧ k≤t ∧ t≤k+3 := by
  unfold Fans at f
  choose! U b d using f
  have l (y) (Y : y∈S) := bigger (d y Y) a
  have u (y : ℕ) (Y : y∈S) := liftOdd (show 0<y by have := l y Y;omega) (d y Y).1 h
    (by have := b y Y;omega : P+4≤k-U y)
  choose! X T g lo hi _ e using u
  have inj : Set.InjOn X S := by
    intro y Y w W H
    exact (Tao.two_pow_mul_odd_cancel (Nat.odd_iff.mpr (d y Y).2.1) (Nat.odd_iff.mpr (d w W).2.1)
      (by rw [←e y Y,←e w W,H] : 2^T y*y=2^T w*w)).2
  refine ⟨S.image X,card_image_of_injOn inj,?_⟩
  intro x H
  obtain ⟨y,Y,rfl⟩ := mem_image.mp H
  have := l y Y
  have g0 := compose (d y Y) (g y Y) (by omega)
  rw [add_comm 1 A] at g0
  have := b y Y
  have := lo y Y
  have := hi y Y
  exact ⟨_,g0,by omega,by omega⟩
#print axioms layer
#print axioms spread
#print axioms equalize
end
end StripCentralFan
