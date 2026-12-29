-- Lean 4.30.0-rc2. Independent finite control on original adjacent sources.
import StripCoupledNested
namespace StripCoupledDelay
open Clock24 CrossScale GateTest FloorVisits Finset Classical StripPrice GuardClockTail
noncomputable section
variable {j x y u v a b t m n i : ℕ}

open StripCoupledWide StripCoupledGuard StripCoupledGroup
variable {V S : Finset ℕ}
def delay (j : ℕ) (S : Finset ℕ) :=
  ∀ i∈S,∀ t∈S,i≠t → ∀ a≤1,∀ m≤39800*j,∀ n≤39800*j,
    run (X j i+a) m ≠ run (X j t+a) n

theorem noHit (p : 2^48≤j) (c : Band j x) (l : i<39800*j) : ¬IslandRestart.Hit (8264*j) x i := by
  intro e
  unfold IslandRestart.Hit at e
  have v : 2^(84*(odds x i/53))≤3^odds x i := by
    rw [pow_mul]
    apply (Nat.pow_le_pow_left (by decide : 2^84≤3^53) _).trans
    rw [←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have a := (Nat.mul_le_mul_right _ v).trans e
  rw [←pow_add] at a
  have := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp a
  have := c.2.2 i (by omega)
  omega

theorem hold (p : 2^48≤j) (c : Band j x) (d : Band j y)
    (a : m≤39800*j) (b : n≤39800*j)
    (h : y≤x+2^(10000*j)) (g : x≤y+2^(10000*j))
    (e : run x m=run y n) : x<y+2^(8265*j) := by
  have eq : m=n ∧ odds x m=odds y n := by
    rcases le_total m n with o|o
    · exact clock p c d o (by omega) h g e
    obtain ⟨i,u⟩ := clock p d c o (by omega) g h e.symm
    exact ⟨i.symm,u.symm⟩
  obtain ⟨rfl,r⟩ := eq
  have u := IslandRestart.box (t:=m) (fun i v => noHit p d (v.trans_le a))
  unfold OddCharge.top at u
  rw [←e,←r] at u
  have b0 := Nat.le_of_mul_le_mul_left ((OddCharge.ordered x m).trans u)
    (Nat.pow_pos (by decide : 0<3))
  have l : m*2^(8264*j)<2^(8265*j) := by
    rw [show 8265*j=j+8264*j by omega,pow_add]
    exact Nat.mul_lt_mul_of_pos_right (by have := room p;omega) (Nat.two_pow_pos _)
  omega

theorem unique (p : 2^48≤j) (s : i∈pool j) (d : t∈pool j)
    (h : i/2^(8276*j)=t/2^(8276*j)) (k : i%2^(8261*j)=t%2^(8261*j))
    (l : a≤1) (b : m≤39800*j) (g : n≤39800*j)
    (e : run (X j i+a) m=run (X j t+a) n) : i=t := by
  have r := (StripCoupledDual.box h a).trans (Nat.add_le_add_left
    (Nat.pow_le_pow_right (by decide : 0<2) (show 8280*j≤10000*j by omega)) _)
  have w := (StripCoupledDual.box h.symm a).trans (Nat.add_le_add_left
    (Nat.pow_le_pow_right (by decide : 0<2) (show 8280*j≤10000*j by omega)) _)
  have y := hold p (band p s l) (band p d l) b g w r e
  have z := hold p (band p d l) (band p s l) g b r w e.symm
  have c (i t : ℕ) (w : X j i+a<X j t+a+2^(8265*j)) : i<t+2^(8261*j) := by
    apply Nat.lt_of_mul_lt_mul_left (a:=2^(4*j))
    rw [mul_add,←pow_add,show 4*j+8261*j=8265*j by omega]
    unfold X at w;omega
  have Y := c i t y
  have Z := c t i z
  have A := Nat.mod_add_div i (2^(8261*j))
  rw [k] at A
  have B := Nat.mod_add_div t (2^(8261*j))
  rcases lt_trichotomy (i/2^(8261*j)) (t/2^(8261*j)) with o|o|o
  · have f := Nat.mul_le_mul_left (2^(8261*j)) (Nat.succ_le_of_lt o);rw [Nat.mul_succ] at f;omega
  · rw [o] at A;omega
  have f := Nat.mul_le_mul_left (2^(8261*j)) (Nat.succ_le_of_lt o);rw [Nat.mul_succ] at f;omega

theorem select (p : 2^48≤j) (s : V⊆pool j) (h : 2^(8268*j)<V.card)
    (w : ∀ i∈V,∀ k∈V,i/2^(8276*j)=k/2^(8276*j)) :
    ∃ S⊆V,2^(7*j)<S.card ∧ delay j S := by
  have r : Fintype.card (Fin (2^(8261*j)))*2^(7*j)<V.card := by
    rw [Fintype.card_fin,←pow_add,show 8261*j+7*j=8268*j by omega]
    exact h
  obtain ⟨S,f,q,b⟩ := pick (StripCoupledDual.bit (8261*j)) r
  refine ⟨S,f,q,?_⟩
  intro i I t T ne a l m g n v e
  exact ne (unique p (s (f I)) (s (f T)) (w _ (f I) _ (f T))
    (congrArg Fin.val (b i I t T)) l g v e)

theorem after (c : Common j b V) (h : i∈V) (d : t∈V) (l : a≤1) (v : 40000*j≤m) :
    run (X j i+a) m=run (X j t+a) m ∧ odds (X j i+a) m=odds (X j t+a) m := by
  obtain ⟨r,L,z,u,w⟩ := c a l
  obtain ⟨x,f⟩ := w i h
  obtain ⟨y,g⟩ := w t d
  rw [←Nat.add_sub_of_le (L.trans v),shifted,shifted,ChargeLanding.splitOdds,
    ChargeLanding.splitOdds,x.1,y.1,f,g]
  exact ⟨rfl,rfl⟩

theorem model (p : 2^48≤j) :
    ∃ V⊆pool j,2^(8268*j)<V.card ∧ Common j (31720*j) V ∧ Avoid j V ∧ Late j V ∧
      (∀ i∈V,∀ t∈V,∀ a≤1,∀ m≥40000*j,run (X j i+a) m=run (X j t+a) m ∧
          odds (X j i+a) m=odds (X j t+a) m) ∧
      (∃ U⊆V,2^(3582*j)<U.card ∧ Common j (36400*j) U) ∧
      (∃ S⊆V,2^(7*j)<S.card ∧ delay j S) := by
  obtain ⟨V,s,l,g,a,r,w⟩ := many p
  refine ⟨V,s,l,g,a,r,fun _ I _ T _ k _ v => after g I T k v,?_,select p s l w⟩
  exact StripCoupledNested.high p s l g w
#print axioms select
#print axioms model
end
end StripCoupledDelay
