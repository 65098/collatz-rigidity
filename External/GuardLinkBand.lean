-- Lean 4.30.0-rc2. Displacement packing on a join, even between independent row populations.
import GuardLinkScale
namespace GuardLinkBand
open GuardLinkScale GuardDualTable GuardDualStrip GuardDualOrder GuardDualSlope GuardDualHalf GuardDualShift
open ForestLateTable Finset Classical
noncomputable section
variable {n : ℕ} {S U : Finset ℕ} {F G : ℕ → Data n} {A : Anchor n}
def val (F G : ℕ → Data n) (j l : Col n) (b c : Bool) (x y : ℕ) (i : ℕ × ℕ) : ℤ :=
  (y:ℤ)*out (G i.2) l c-(x:ℤ)*out (F i.1) j b
theorem gap (f : Ordered S F) (g : Ordered U G)
    {i k} (u : i∈GuardLinkScale.join S U F G A) (v : k∈GuardLinkScale.join S U F G A)
    (e : low (F i.1)<low (F k.1)) {j l : Col n} {d x y : ℕ}
    (w : Offset A j l d (F k.1) (G k.2)) (b c : Bool) (h : 1152*x≤y*2^d) :
    ((y*2^d:ℕ):ℤ)≤576*(val F G j l b c x y k-val F G j l b c x y i) := by
  have a := (f.2.2 _ (mem u).1 _ (mem v).1 e j j b b).1
  have t := (g.2.2 _ (mem u).2.1 _ (mem v).2.1 ((align f g u v).mp e) l l c c).1
  have z := GuardLinkScale.across f g u v e w b c
  have m : y*2^d+576*x*sep (F i.1) (F k.1) j b≤576*y*sep (G i.2) (G k.2) l c := by
    linarith only [Nat.mul_le_mul_left y z,Nat.mul_le_mul_right (sep (F i.1) (F k.1) j b) h,
      Nat.mul_le_mul_left (y*2^d) a]
  unfold sep at m a t
  have q : out (F i.1) j b≤out (F k.1) j b := by omega
  have r : out (G i.2) l c≤out (G k.2) l c := by omega
  zify [q,r] at m
  unfold val
  push_cast
  linarith only [m]
theorem interval (f : Ordered S F) (g : Ordered U G)
    {r} (u : r∈GuardLinkScale.join S U F G A)
    {j l : Col n} {d x y : ℕ}
    (w : Offset A j l d (F r.1) (G r.2)) (b c : Bool) (h : 1152*x≤y*2^d) (p : 0<y)
    (s : ℤ) (W : ℕ) :
    let V := (GuardLinkScale.join S U F G A).filter fun i => val F G j l b c x y i∈Icc s (s+W)
    V.card ≤ 576*W/(y*2^d)+1 := by
  let m := val F G j l b c x y
  let B := y*2^d
  let key := fun i => (576*(m i-s).toNat)/B
  have pos : 0<B := by unfold B;positivity
  let V := (GuardLinkScale.join S U F G A).filter fun i => m i∈Icc s (s+W)
  have box (i) (v : i∈V) := mem_Icc.mp (mem_filter.mp v).2
  have step {i k} (a : i∈V) (z : k∈V) (e : low (F i.1)<low (F k.1)) : key i<key k := by
    have t : (B:ℤ)≤576*(m k-m i) :=
      gap f g (mem_filter.mp a).1 (mem_filter.mp z).1 e
        (move f g u (mem_filter.mp z).1 w) b c h
    have := box i a
    have := box k z
    apply Nat.le_div_iff_mul_le pos |>.mpr
    change (576*(m i-s).toNat/B+1)*B≤_
    rw [add_mul,one_mul]
    have := Nat.div_mul_le_self (576*(m i-s).toNat) B
    omega
  change V.card≤_
  rw [← card_range (576*W/(y*2^d)+1)]
  apply card_le_card_of_injOn key
  · intro i a
    have := box i a
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.mul_le_mul_left _
      (show (m i-s).toNat≤W by omega))))
  intro i a k z e
  rcases lt_trichotomy (low (F i.1)) (low (F k.1)) with q|q|q
  · exact ((step a z q).ne e).elim
  · exact GuardLinkScale.inject f g (mem_filter.mp a).1 (mem_filter.mp z).1 q
  exact ((step z a q).ne e.symm).elim

theorem double (f : Ordered S F) (g : Ordered U G)
    {i k} (u : i∈GuardLinkScale.join S U F G A) (v : k∈GuardLinkScale.join S U F G A)
    (ne : i≠k) {j l : Col n} {b c : Bool}
    (e : out (F i.1) j b=out (G i.2) l c) (z : out (F k.1) j b=out (G k.2) l c) :
    (F i.1).h j+(G i.2).h A.s≤(F i.1).h A.r+(G i.2).h l+9 := by
  by_contra! t
  have d : Offset A j l 10 (F i.1) (G i.2) := by unfold Offset;omega
  have a {i k} (u : i∈GuardLinkScale.join S U F G A) (v : k∈GuardLinkScale.join S U F G A)
      (r : low (F i.1)<low (F k.1)) (w : Offset A j l 10 (F k.1) (G k.2))
      (e : out (F i.1) j b=out (G i.2) l c) (z : out (F k.1) j b=out (G k.2) l c) : False := by
    have m := GuardLinkScale.across f g u v r w b c
    have p := (f.2.2 _ (mem u).1 _ (mem v).1 r j j b b).1
    unfold sep at m p
    rw [e,z] at m p
    omega
  rcases lt_trichotomy (low (F i.1)) (low (F k.1)) with h|h|h
  · exact a u v h (move f g u v d) e z
  · exact ne (GuardLinkScale.inject f g u v h)
  exact a v u h d z e
#print axioms interval
#print axioms double
end
end GuardLinkBand
