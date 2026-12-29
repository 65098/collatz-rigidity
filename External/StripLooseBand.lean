-- Lean 4.30.0-rc2. GuardLinkScale and GuardLinkBand with the weaker Loose hypotheses.
import StripLoose
namespace StripLooseBand
open GuardLinkScale GuardLinkBand GuardDualTable GuardDualStrip GuardDualSlope
open StripLoose GuardDualHalf ForestLateTable Finset Classical
noncomputable section
variable {n : ℕ} {S U : Finset ℕ} {F G : ℕ → Data n} {A : Anchor n} {i k : ℕ × ℕ}
theorem mono (g : Loose S F) {i k} (u : i∈S) (v : k∈S) (j : Col n) (b : Bool) :
    low (F i)<low (F k) ↔ out (F i) j b<out (F k) j b := by
  have d {i k} (u : i∈S) (v : k∈S) (e : low (F i)<low (F k)) : out (F i) j b<out (F k) j b := by
    have z := (g.2.2 i u k v e j j b b).1
    unfold sep at z;omega
  refine ⟨d u v,fun e => ?_⟩
  rcases lt_trichotomy (low (F i)) (low (F k)) with h|h|h
  · exact h
  · exact (e.ne (congrArg (fun t => out (F t) j b) (g.2.1 u v h))).elim
  exact (e.not_ge (d v u h).le).elim
theorem align (f : Loose S F) (g : Loose U G)
    (u : i∈GuardLinkScale.join S U F G A) (v : k∈GuardLinkScale.join S U F G A) :
    low (F i.1)<low (F k.1) ↔ low (G i.2)<low (G k.2) := by
  obtain ⟨a,b,c⟩ := mem u
  obtain ⟨x,y,z⟩ := mem v
  rw [StripLooseBand.mono f a x A.r A.side,StripLooseBand.mono g b y A.s A.side,c,z]
theorem inject (f : Loose S F) (g : Loose U G)
    (u : i∈GuardLinkScale.join S U F G A) (v : k∈GuardLinkScale.join S U F G A) (e : low (F i.1)=low (F k.1)) : i=k := by
  have h : low (G i.2)=low (G k.2) := by
    have := StripLooseBand.align f g u v
    have := StripLooseBand.align f g v u
    omega
  exact Prod.ext (f.2.1 (mem u).1 (mem v).1 e)
    (g.2.1 (mem u).2.1 (mem v).2.1 h)

theorem move (f : Loose S F) (g : Loose U G)
    (u : i∈GuardLinkScale.join S U F G A) (v : k∈GuardLinkScale.join S U F G A)
    {j l : Col n} {d} (e : Offset A j l d (F i.1) (G i.2)) :
    Offset A j l d (F k.1) (G k.2) := by
  have a := f.1.1.2 _ (mem u).1 _ (mem v).1
  have b := g.1.1.2 _ (mem u).2.1 _ (mem v).2.1
  unfold Offset at *
  rwa [← (a A.r).1,← (a j).1,← (b A.s).1,← (b l).1]

theorem across (f : Loose S F) (g : Loose U G)
    (u : i∈GuardLinkScale.join S U F G A) (v : k∈GuardLinkScale.join S U F G A)
    (e : low (F i.1)<low (F k.1)) {j l : Col n} {d}
    (w : Offset A j l d (F k.1) (G k.2)) (b c : Bool) :
    2^d*sep (F i.1) (F k.1) j b≤576*sep (G i.2) (G k.2) l c := by
  obtain ⟨a,h,q⟩ := mem u
  obtain ⟨x,y,z⟩ := mem v
  have P := (f.2.2 _ a _ x e j A.r b A.side).2
  have Q := (g.2.2 _ h _ y ((StripLooseBand.align f g u v).mp e) A.s l A.side c).2
  have t : sep (F i.1) (F k.1) A.r A.side=sep (G i.2) (G k.2) A.s A.side := by
    rw [sep,sep,q,z]
  rw [t] at P
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos ((F k.1).h A.r+(G k.2).h l))
  rw [← mul_assoc,← pow_add]
  apply (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<2) w)).trans
  rw [pow_add,pow_add]
  linarith only [Nat.mul_le_mul_left (2^(G k.2).h A.s) P,Nat.mul_le_mul_left (2^(F k.1).h A.r) Q]
theorem gap (f : Loose S F) (g : Loose U G)
    {i k} (u : i∈GuardLinkScale.join S U F G A) (v : k∈GuardLinkScale.join S U F G A)
    (e : low (F i.1)<low (F k.1)) {j l : Col n} {d x y : ℕ}
    (w : Offset A j l d (F k.1) (G k.2)) (b c : Bool) (h : 1152*x≤y*2^d) :
    ((y*2^d:ℕ):ℤ)≤576*(GuardLinkBand.val F G j l b c x y k-GuardLinkBand.val F G j l b c x y i) := by
  have a := (f.2.2 _ (mem u).1 _ (mem v).1 e j j b b).1
  have t := (g.2.2 _ (mem u).2.1 _ (mem v).2.1 ((StripLooseBand.align f g u v).mp e) l l c c).1
  have z := StripLooseBand.across f g u v e w b c
  have m : y*2^d+576*x*sep (F i.1) (F k.1) j b≤576*y*sep (G i.2) (G k.2) l c := by
    linarith only [Nat.mul_le_mul_left y z,Nat.mul_le_mul_right (sep (F i.1) (F k.1) j b) h,
      Nat.mul_le_mul_left (y*2^d) a]
  unfold sep at m a t
  have q : out (F i.1) j b≤out (F k.1) j b := by omega
  have r : out (G i.2) l c≤out (G k.2) l c := by omega
  zify [q,r] at m
  unfold GuardLinkBand.val
  push_cast
  linarith only [m]
theorem interval (f : Loose S F) (g : Loose U G)
    {r} (u : r∈GuardLinkScale.join S U F G A)
    {j l : Col n} {d x y : ℕ}
    (w : Offset A j l d (F r.1) (G r.2)) (b c : Bool) (h : 1152*x≤y*2^d) (p : 0<y)
    (s : ℤ) (W : ℕ) :
    let V := (GuardLinkScale.join S U F G A).filter fun i => GuardLinkBand.val F G j l b c x y i∈Icc s (s+W)
    V.card ≤ 576*W/(y*2^d)+1 := by
  let m := GuardLinkBand.val F G j l b c x y
  let B := y*2^d
  let key := fun i => (576*(m i-s).toNat)/B
  have pos : 0<B := by unfold B;positivity
  let V := (GuardLinkScale.join S U F G A).filter fun i => m i∈Icc s (s+W)
  have box (i) (v : i∈V) := mem_Icc.mp (mem_filter.mp v).2
  have step {i k} (a : i∈V) (z : k∈V) (e : low (F i.1)<low (F k.1)) : key i<key k := by
    have t : (B:ℤ)≤576*(m k-m i) :=
      StripLooseBand.gap f g (mem_filter.mp a).1 (mem_filter.mp z).1 e
        (StripLooseBand.move f g u (mem_filter.mp z).1 w) b c h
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
  · exact StripLooseBand.inject f g (mem_filter.mp a).1 (mem_filter.mp z).1 q
  exact ((step z a q).ne e.symm).elim


#print axioms interval
end
end StripLooseBand
