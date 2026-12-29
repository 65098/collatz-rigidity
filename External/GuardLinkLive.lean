-- Lean 4.30.0-rc2. Relative budget against live table scale and arbitrary overlap losses.
import GuardLinkTrim
namespace GuardLinkLive
open GuardLinkScale GuardDualTable GuardDualShift GuardDualFuture ForestGateFamily
open ForestLateList Classical Finset ForestLateTable ForestLateScale IslandPortDigitAfter
noncomputable section
variable {n : ℕ} {S U0 : Finset ℕ} {F G : ℕ → Data n} {H : Anchor n}
theorem count (f : Ordered S F) (g : Ordered U0 G)
    {r} (w : r∈GuardLinkScale.join S U0 F G H)
    {j l : Col n} {s : ℕ} (d : Offset H j l (14+s) (F r.1) (G r.2))
    {K R : ℕ} (k : 1≤K) (p : 2^height n≤K*(2^s*R)) (T : ℕ) :
    ((GuardLinkScale.join S U0 F G H).filter fun i =>
      Near K T ((F i.1).z j) ((G i.2).v l)).card ≤ (2*T+1)*7*(3*R+1) := by
  let B := den T
  let cells := fun c => (GuardLinkScale.join S U0 F G H).filter fun i =>
    GuardLinkBand.val F G j l false true c B i∈Icc (-(↑(24*B*(2^s*R):ℕ):ℤ)) (-(↑(24*B*(2^s*R):ℕ):ℤ)+(48*B*(2^s*R):ℕ))
  let U := (nums T).filter fun c => c≤8*B
  have h : U.card ≤ (2*T+1)*7 := (card_filter_le ..).trans (ForestLateList.size T)
  have sub : ((GuardLinkScale.join S U0 F G H).filter fun i => Near K T ((F i.1).z j) ((G i.2).v l))⊆U.biUnion cells := by
    intro i v
    obtain ⟨a,b⟩ := mem_filter.mp v
    obtain ⟨x,s,y,t,u,f,z,r1,r2⟩ := GuardLinkNear.cover k p (f.1.1.1 _ (mem a).1) (g.1.1.1 _ (mem a).2.1) b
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
  apply (GuardLinkBand.interval f g w d false true (by
    have := Nat.mul_le_mul_left B (Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_add_right 14 s))
    omega : 1152*c≤B*2^(14+s)) pos (-(↑(24*B*(2^s*R):ℕ):ℤ)) (48*B*(2^s*R))).trans
  apply Nat.add_le_add_right
  apply Nat.div_le_of_le_mul
  rw [pow_add (2:ℕ) 14 s]
  linarith only [Nat.zero_le (B*2^s*R)]

def bits (n : ℕ) := 97*height n/100
def price (n m : ℕ) := 5*clock ((n+2)^6)+14+m
def noise (n m t : ℕ) := 2^(height n-cut n t-price n m)
def size (n m : ℕ) := 2^(bits n-m-1)
theorem budget {m : ℕ} (u : price n m≤height n/100) :
    2*(n+1)^2*((last n+1)*((n+1)^2*(2^(height n-cut n 0-price n m+7)))) ≤ size n m := by
  let c := clock ((n+2)^6)
  have e : 7*(n+2)^6<2^c := Nat.lt_log2_self
  have z := Nat.le_self_pow (by decide : 6≠0) (n+2)
  have h : (n+1)^2≤2^(c*2) := by rw [pow_mul];exact Nat.pow_le_pow_left (by omega) _
  have w : last n+1≤2^c := by
    have a := Nat.pow_le_pow_left (show n+1≤n+2 by omega) 6
    unfold last height;omega
  apply (Nat.mul_le_mul (Nat.mul_le_mul_left 2 h)
    (Nat.mul_le_mul w (Nat.mul_le_mul_right _ h))).trans
  rw [← pow_succ',← pow_add,← pow_add,← pow_add,size]
  apply Nat.pow_le_pow_right (by decide)
  unfold bits cut last price c at *
  omega
theorem point {m t s : ℕ} (u : price n m≤height n/100) (l : t≤last n) (v : s≤price n m) :
    2^height n≤2^(cut n t+(price n m-s))*(2^s*noise n m t) ∧
    (2*2^t+1)*7*(3*noise n m t+1)≤2^(height n-cut n 0-price n m+7) := by
  constructor
  · rw [noise,← pow_add,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by unfold cut last at *;omega)
  have y : (2*2^t+1)*7≤2^(t+5) := by
    rw [pow_add];have := Nat.two_pow_pos t;omega
  have b : 3*noise n m t+1≤2^(height n-cut n t-price n m+2) := by
    unfold noise;rw [pow_add];have := Nat.two_pow_pos (height n-cut n t-price n m);omega
  apply (Nat.mul_le_mul y b).trans
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by unfold cut last at *;omega)
def saving (m : ℕ) (A : Anchor n) (X Y : Data n) (j l : Col n) :=
  min (price n m) (X.h j+Y.h A.s-(X.h A.r+Y.h l+14))
def Good (m : ℕ) (A : Anchor n) (X Y : Data n) :=
  ∀ t≤last n,∀ j l, Offset A j l 14 X Y →
    ¬Near (2^(cut n t+(price n m-saving m A X Y j l))) (2^t) (X.z j) (Y.v l)
def bad (m : ℕ) (S U : Finset ℕ) (F G : ℕ → Data n) (A : Anchor n) :=
  (GuardLinkScale.join S U F G A).filter fun i => ¬Good m A (F i.1) (G i.2)
theorem bound {m} (u : price n m≤height n/100) (f : Ordered S F) (g : Ordered U0 G)
    (A : Anchor n) :
    (bad m S U0 F G A).card≤(last n+1)*((n+1)^2*2^(height n-cut n 0-price n m+7)) := by
  let W := GuardLinkScale.join S U0 F G A
  let V := fun t (q : Col n × Col n) => W.filter fun i =>
    Offset A q.1 q.2 14 (F i.1) (G i.2) ∧
    Near (2^(cut n t+(price n m-saving m A (F i.1) (G i.2) q.1 q.2))) (2^t)
      ((F i.1).z q.1) ((G i.2).v q.2)
  let J := fun t => univ.biUnion (V t)
  have h (t) (l : t≤last n) : (J t).card≤(n+1)^2*2^(height n-cut n 0-price n m+7) := by
    have z (q : Col n × Col n) : (V t q).card ≤ 2^(height n-cut n 0-price n m+7) := by
      by_cases e : (V t q).Nonempty
      · obtain ⟨i,a⟩ := e
        obtain ⟨v,b,_⟩ := mem_filter.mp a
        let s := saving m A (F i.1) (G i.2) q.1 q.2
        have o : s≤price n m := min_le_left .. 
        have d : Offset A q.1 q.2 (14+s) (F i.1) (G i.2) := by
          unfold Offset at *
          unfold s saving;omega
        obtain ⟨p,r⟩ := GuardLinkLive.point u l o
        apply le_trans _ r
        apply le_trans _ (GuardLinkLive.count f g v d (Nat.two_pow_pos _) p (2^t))
        apply card_le_card
        intro k y
        obtain ⟨w,_,e⟩ := mem_filter.mp y
        have a1 := f.1.1.2.1 _ (mem v).1 _ (mem w).1
        have a2 := g.1.1.2.1 _ (mem v).2.1 _ (mem w).2.1
        have eq : saving m A (F k.1) (G k.2) q.1 q.2=s := by
          unfold s saving
          rw [(a1 q.1).1,(a1 A.r).1,(a2 A.s).1,(a2 q.2).1]
        rw [eq] at e
        exact mem_filter.mpr ⟨w,e⟩
      simp [not_nonempty_iff_eq_empty.mp e]
    apply card_biUnion_le.trans
    have r := sum_le_card_nsmul univ (fun q => (V t q).card) _ (fun q _ => z q)
    simpa only [Col,smul_eq_mul,card_univ,Fintype.card_prod,Fintype.card_fin,pow_two] using r
  have sub : bad m S U0 F G A ⊆ (range (last n+1)).biUnion J := by
    intro i v
    obtain ⟨q,b⟩ := mem_filter.mp v
    unfold Good at b
    push Not at b
    obtain ⟨t,l,j,k,w,z⟩ := b
    exact mem_biUnion.mpr ⟨t,mem_range.mpr (Nat.lt_succ_of_le l),mem_biUnion.mpr
      ⟨(j,k),mem_univ _,mem_filter.mpr ⟨q,w,z⟩⟩⟩
  apply ((card_le_card sub).trans card_biUnion_le).trans
  have z := sum_le_card_nsmul (range (last n+1)) (fun t => (J t).card) _ 
    (fun t l => h t (Nat.le_of_lt_succ (mem_range.mp l)))
  simpa only [card_range,smul_eq_mul] using z

def allBad (m : ℕ) (S U : Finset ℕ) (F G : ℕ → Data n) :=
  (univ : Finset (Bool × Col n × Col n)).biUnion fun p => bad m S U F G ⟨p.2.1,p.2.2,p.1⟩
theorem total {m} (u : price n m≤height n/100) (f : Kept S F) (g : Kept U0 G) :
    (allBad m S U0 F G).card≤size n m := by
  apply le_trans _ (GuardLinkLive.budget u)
  apply card_biUnion_le.trans
  have z := sum_le_card_nsmul (univ : Finset (Bool × Col n × Col n))
    (fun p => (bad m S U0 F G ⟨p.2.1,p.2.2,p.1⟩).card) _
    (fun p _ => GuardLinkLive.bound u f.1.1 g.1.1 _)
  simpa only [Col,smul_eq_mul,card_univ,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,pow_two] using z
#print axioms total
end
end GuardLinkLive
