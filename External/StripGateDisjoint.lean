-- Lean 4.30.0-rc2. No pair of different levels on a retained low-word chain
-- can use the same gate vertex, even at different arrival clocks.
import StripGateClock
namespace StripGateDisjoint
open StripGateClock CrossScale Clock24 OddCharge ChargeSeparation Classical Finset
noncomputable section
def cut (h : ℕ) := h/40
def size (h k : ℕ) := k+3-cut h
def tag (h k i t p q y : ℕ) :=
  let x := y%2^(k+1)
  2^h≤y ∧ 0<x ∧ run x i=run y t ∧ odds x i=p ∧ odds y t=q ∧
    2^cut h*loss x i≤top x i ∧ 2^cut h*loss y t≤top y t
def group (h k i t p q : ℕ) := (range (2^(h+1))).filter (tag h k i t p q)

theorem apart {h k i t p q y z : ℕ} (d : k<h) (e : cut h≤k)
    (u : tag h k i t p q y) (v : tag h k i t p q z)
    (l : y<z) (m : y/2^(k+1)=z/2^(k+1)) :
    z-y<2^(size h k) := by
  let X := 2^(k+1)
  let a := y%X
  let b := z%X
  let c := X*(y/X)
  obtain ⟨r,g,f,s,o,w,_⟩ := u
  obtain ⟨_,_,f',s',o',_,w'⟩ := v
  have t0 : a+c=y := Nat.mod_add_div _ _
  have t1 : b+c=z := by unfold b c X;rw [m,Nat.mod_add_div]
  have a0 : a<X := Nat.mod_lt _ (by unfold X;positivity)
  have b0 : b<X := Nat.mod_lt _ (by unfold X;positivity)
  have c0 : X≤c := Nat.le_mul_of_pos_right _ (Nat.div_pos
    ((Nat.pow_le_pow_right (by decide : 0<2) d).trans r) (by unfold X;positivity))
  have g1 : a+(z-y)=b := by omega
  have t2 : a+(z-y)+c=z := by omega
  have n := width a c (z-y) i t i t (2^cut h)
    (by rw [t0];exact f) (by rw [t2,g1];exact f') (by omega)
    (by rw [t2,t0,g1];unfold a b;rw [s,o',o,s'];omega) g w (by rw [t2];exact w')
  rw [g1,← mul_assoc,mul_comm (2^cut h),mul_assoc] at n
  have r0 : 2*((a+c)*b)<c*(4*X) := by
    calc
      _ < 2*((2*c)*X) := Nat.mul_lt_mul_of_pos_left
        (Nat.mul_lt_mul_of_le_of_lt (by omega) b0 (by omega)) (by decide)
      _ = _ := by ring
  have b1 := Nat.lt_of_mul_lt_mul_left (n.trans_lt r0)
  apply Nat.lt_of_mul_lt_mul_left (a:=2^cut h)
  rwa [← pow_add,show cut h+size h k=k+1+2 by unfold size;omega,
    pow_add (2:ℕ) (k+1) 2,mul_comm (2^(k+1)) ((2:ℕ)^2),show (2:ℕ)^2=4 by decide]

theorem one {h k : ℕ} (d : k<h) (e : cut h≤k) (i t p q : ℕ) :
    (group h k i t p q).card * 2^cut h ≤ 4*2^(h+1) := by
  have g : (group h k i t p q).card ≤ 2^(h-k)*2^(size h k) := by
    rw [← card_range (2^(h-k)),← card_range (2^(size h k)),← card_product]
    apply card_le_card_of_injOn (fun y => (y/2^(k+1),y%2^(size h k)))
    · intro y m
      refine mem_product.mpr ⟨mem_range.mpr ?_,mem_range.mpr (Nat.mod_lt _ (Nat.two_pow_pos _))⟩
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _),← pow_add,show h-k+(k+1)=h+1 by omega]
      exact mem_range.mp (mem_filter.mp m).1
    have a {y z} (u : y∈group h k i t p q) (v : z∈group h k i t p q)
        (l : y<z) (m : y/2^(k+1)=z/2^(k+1)) (r : y%2^(size h k)=z%2^(size h k)) : False :=
      (apart d e (mem_filter.mp u).2 (mem_filter.mp v).2 l m).not_ge
        (Nat.le_of_dvd (by omega) ((Nat.modEq_iff_dvd' l.le).mp r))
    intro y u z v r
    rcases lt_trichotomy y z with l|l|l
    · exact (a u v l (congrArg Prod.fst r) (congrArg Prod.snd r)).elim
    · exact l
    exact (a v u l (congrArg Prod.fst r.symm) (congrArg Prod.snd r.symm)).elim
  apply (Nat.mul_le_mul_right _ g).trans
  rw [← pow_add,← pow_add,show h-k+size h k+cut h=2+(h+1) by unfold size;omega,pow_add]
  exact le_rfl
#print axioms apart
#print axioms one
end
end StripGateDisjoint
