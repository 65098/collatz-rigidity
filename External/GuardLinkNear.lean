-- Lean 4.30.0-rc2. Extend the engineering team's compressed list to two actual tables.
import GuardLinkBand
import ForestLateCount
namespace GuardLinkNear
open GuardLinkScale GuardDualTable GuardDualShift GuardDualFuture ForestGateFamily
open ForestLateList Classical Finset CrossScale Clock24 FloorVisits IslandPortGateDest
noncomputable section
variable {n : ℕ} {S U0 : Finset ℕ} {F G : ℕ → Data n} {H : Anchor n}
theorem cover {K T R : ℕ} (k : 1≤K) (p : 2^height n≤K*R) {F G : Data n} (g : Ok F) (d0 : Ok G)
    {j l : Fin (n+1)} (e : Near K T (F.z j) (G.v l)) :
    ∃ a∈list T, ∃ b∈list T, 0<b ∧ a≤8*b ∧ b≤8*a ∧
      a*F.z j≤b*G.v l+24*b*R ∧ b*G.v l≤a*F.z j+24*b*R := by
  obtain ⟨t,f,u,c,h,v,q,r⟩ := e
  obtain ⟨y,m,z,_⟩ := g.2 j
  obtain ⟨y',m',_,w,_⟩ := d0.2 l
  have high {F : Data n} (g : Ok F) {x a i : ℕ} (d : Fin (n+1)) (s : X F d≤x) (b : Landing (2^height n) x a i) :
      2^height n < 2*a := by
    obtain ⟨o,s0,_⟩ := g.2 d
    have low := (mem_filter.mp (StripGateDual.edgeOf (mem_filter.mp s0).1)).2.1
    apply highSide b
    by_contra! l0
    have d0 := b.1.trans_le b.2.1
    rw [Nat.eq_zero_of_le_zero l0,run] at d0
    exact (Nat.pow_lt_pow_right (by decide : 1<2)
      (show height n<F.h d by have := o.1; unfold height; omega)).not_ge (low.trans (s.trans d0))
  have a0 := ratio k v q
  have b0 := ratio k h r
  obtain ⟨i,x1,x2⟩ := strip k p (high g j le_rfl z) w.2.1 a0 b0
  have i' := (strip k p (high d0 l (Nat.le_succ _) w) z.2.1 b0 a0).1
  have L {x i t : ℕ} (a : i≤T) (b : t≤T) : A (odds x i) t∈list T :=
    mem_image.mpr ⟨(_,t),mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
      ((ForestGateFiber.oddCount x _).trans a)),mem_range.mpr (Nat.lt_succ_of_le b)⟩,rfl⟩
  exact ⟨_,L f c,_,L c f,by unfold A;positivity,i,i',x1,x2⟩


theorem count (f : Ordered S F) (g : Ordered U0 G)
    {r} (w : r∈GuardLinkScale.join S U0 F G H)
    {j l : Col n} (d : Offset H j l 14 (F r.1) (G r.2))
    {K R : ℕ} (k : 1≤K) (p : 2^height n≤K*R) (T : ℕ) :
    ((GuardLinkScale.join S U0 F G H).filter fun i =>
      Near K T ((F i.1).z j) ((G i.2).v l)).card ≤ (2*T+1)*7*(3*R+1) := by
  let B := den T
  let cells := fun c => (GuardLinkScale.join S U0 F G H).filter fun i =>
    GuardLinkBand.val F G j l false true c B i∈Icc (-(↑(24*B*R:ℕ):ℤ)) (-(↑(24*B*R:ℕ):ℤ)+(48*B*R:ℕ))
  let U := (nums T).filter fun c => c≤8*B
  have h : U.card ≤ (2*T+1)*7 := (card_filter_le ..).trans (ForestLateList.size T)
  have sub : ((GuardLinkScale.join S U0 F G H).filter fun i => Near K T ((F i.1).z j) ((G i.2).v l))⊆U.biUnion cells := by
    intro i v
    obtain ⟨a,b⟩ := mem_filter.mp v
    obtain ⟨x,s,y,t,u,f,z,r1,r2⟩ := cover k p (f.1.1.1 _ (mem a).1) (g.1.1.1 _ (mem a).2.1) b
    obtain ⟨c,m,e⟩ := ForestLateList.mem s t f z
    have cb : c≤8*B := by
      apply Nat.le_of_mul_le_mul_right _ u
      rw [← e,mul_right_comm 8]
      exact Nat.mul_le_mul_right _ f
    obtain ⟨x1,x2⟩ := ForestLateCount.rescale u e r1 r2
    refine mem_biUnion.mpr ⟨c,mem_filter.mpr ⟨m,cb⟩,mem_filter.mpr ⟨a,mem_Icc.mpr ?_⟩⟩
    simp only [GuardLinkBand.val,GuardDualSlope.out,B,Bool.false_eq_true,↓reduceIte]
    zify at x1 x2
    push_cast
    constructor <;> linarith only [x1,x2]
  apply ((card_le_card sub).trans card_biUnion_le).trans
  apply le_trans _ (Nat.mul_le_mul_right _ h)
  rw [← smul_eq_mul]
  apply sum_le_card_nsmul
  intro c v
  have fc : c≤8*B := (mem_filter.mp v).2
  have pos : 0<B := by unfold B den A; positivity
  apply (GuardLinkBand.interval f g w d false true (by omega : 1152*c≤B*2^14) pos (-(↑(24*B*R:ℕ):ℤ)) (48*B*R)).trans
  apply Nat.add_le_add_right
  apply Nat.div_le_of_le_mul
  linarith only [Nat.zero_le (B*R)]

#print axioms count
end
end GuardLinkNear
