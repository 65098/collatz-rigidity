-- Lean 4.30.0-rc2. Late near approach while both paths remain high.
import GuardDualShift
namespace GuardDualFuture
open GuardDualTable GuardDualSync GuardDualStrip GuardDualHalf GuardDualShift
open ForestGateFamily ForestDualGate GateTest Classical Finset CrossScale Clock24
open FloorVisits IslandPortGateDest
noncomputable section
def High (K x t : ℕ) := ∀ i<t,K*t≤run x i
def Close (K x y : ℕ) := K*x≤(K+1)*y ∧ K*y≤(K+1)*x
def A (s t : ℕ) := 3^s*2^t
theorem loss {K x t : ℕ} (k : 1≤K) (h : High K x t) :
    K*(2^t*run x t)≤(K+1)*(3^odds x t*x) := by
  by_cases e : t=0
  · subst t;simp [run,odds,add_mul]
  have g := GuardPeakClock.loss (a:=K*t) t h
  have f := ForestGateFiber.oddCount x t
  have u := OddCharge.ordered x t
  unfold OddCharge.base OddCharge.top at u
  apply Nat.le_of_mul_le_mul_left _ (show 0<t by omega)
  have c := Nat.mul_le_mul_left (2^t*run x t) (Nat.le_mul_of_pos_left t k)
  have p : 2*(2^t*run x t) ≤ 3*(3^odds x t*x) := by
    apply Nat.le_of_mul_le_mul_left _ (show 0<K*t by positivity)
    linarith only [c,g,Nat.mul_le_mul_right (2^t*run x t) f]
  linarith only [g,Nat.mul_le_mul_left t p,Nat.mul_le_mul_right (2^t*run x t) f,
    Nat.zero_le (t*(3^odds x t*x))]
theorem ratio {K x y t u : ℕ} (k : 1≤K) (v : High K y u)
    (h : K*run x t≤(K+1)*run y u) :
    K*(A (odds x t) u*x) ≤ (K+3)*(A (odds y u) t*y) := by
  have l := OddCharge.ordered x t
  unfold OddCharge.base OddCharge.top at l
  have e := loss k v
  unfold A
  apply Nat.le_of_mul_le_mul_left _ k
  linarith only [Nat.mul_le_mul_left (K*K*2^u) l,Nat.mul_le_mul_left (K*2^t*2^u) h,
    Nat.mul_le_mul_left ((K+1)*2^t) e,Nat.mul_le_mul_right (3^odds y u*2^t*y) k]

theorem strip {K x y N R a b : ℕ} (k : 1≤K) (p : N≤K*R)
    (z : N<2*x) (w : y≤N)
    (l : K*(a*x)≤(K+3)*(b*y)) (r : K*(b*y)≤(K+3)*(a*x)) :
    a≤8*b ∧ a*x≤b*y+24*b*R ∧ b*y≤a*x+24*b*R := by
  have v : a≤8*b := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos k (show 0<x by omega))
    linarith only [l,Nat.mul_le_mul_left (K*b) (show y≤2*x by omega),
      Nat.mul_le_mul_right (b*y) k]
  have c : b*y≤b*(K*R) := Nat.mul_le_mul_left _ (w.trans p)
  have s : a*x≤4*b*y := by
    apply Nat.le_of_mul_le_mul_left _ k
    linarith only [l,Nat.mul_le_mul_right (b*y) k]
  refine ⟨v,?_,?_⟩ <;> apply Nat.le_of_mul_le_mul_left _ k <;>
    linarith only [c,l,r,s,Nat.zero_le (b*y)]
variable {n : ℕ} {S : Finset ℕ} {D : ℕ → Data n}
def Near (K T x y : ℕ) := ∃ t≤T, ∃ u≤T, High K x t ∧ High K y u ∧
  Close K (run x t) (run y u)
def list (T : ℕ) := (range (T+1) ×ˢ range (T+1)).image fun z => A z.1 z.2
theorem cover {K T R : ℕ} (k : 1≤K) (p : 2^height n≤K*R) {F : Data n} (g : Ok F)
    {j l : Fin (n+1)} (e : Near K T (F.z j) (F.v l)) :
    ∃ a∈list T, ∃ b∈list T, 0<b ∧ a≤8*b ∧
      shift j l a b F∈Icc (-(↑(24*b*R:ℕ):ℤ)) (-(↑(24*b*R:ℕ):ℤ)+(48*b*R:ℕ)) := by
  obtain ⟨t,f,u,c,h,v,q,r⟩ := e
  obtain ⟨y,m,z,_⟩ := g.2 j
  have low := (mem_filter.mp (StripGateDual.edgeOf (mem_filter.mp m).1)).2.1
  have b : 0<F.m j := by
    by_contra! s
    have d := z.1
    rw [show F.m j=0 by omega] at d
    change X F j=F.z j at d
    have := Nat.pow_lt_pow_right (by decide : 1<2) (show height n<F.h j by
      have := y.1;unfold height;omega)
    have := z.2.1
    omega
  have d := ((g.2 l).2.2.2.1).2.1
  obtain ⟨i,x1,x2⟩ := strip k p (highSide z b) d (ratio k v q) (ratio k h r)
  have L {x i t : ℕ} (a : i≤T) (b : t≤T) : A (odds x i) t∈list T :=
    mem_image.mpr ⟨(_,t),mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
      ((ForestGateFiber.oddCount x _).trans a)),mem_range.mpr (Nat.lt_succ_of_le b)⟩,rfl⟩
  refine ⟨_,L f c,_,L c f,by unfold A;positivity,i,mem_Icc.mpr ?_⟩
  unfold shift
  zify at x1 x2
  push_cast
  constructor <;> linarith only [x1,x2]

theorem count (g : Ordered S D) {r} (w : r∈S) {j l : Fin (n+1)}
    (d : (D r).h l+9≤(D r).h j)
    {K R : ℕ} (k : 1≤K) (p : 2^height n≤K*R) (T : ℕ) :
    (S.filter fun i => Near K T ((D i).z j) ((D i).v l)).card ≤ (T+1)^4*(3*R+1) := by
  let F := fun q : ℕ × ℕ => S.filter fun i =>
    shift j l q.1 q.2 (D i)∈Icc (-(↑(24*q.2*R:ℕ):ℤ)) (-(↑(24*q.2*R:ℕ):ℤ)+(48*q.2*R:ℕ))
  let U := (list T ×ˢ list T).filter fun q => 0<q.2 ∧ q.1≤8*q.2
  have h : U.card≤(T+1)^4 := by
    have m : (list T).card≤(T+1)^2 := card_image_le.trans (by rw [card_product,card_range,pow_two])
    exact (card_filter_le ..).trans (by rw [card_product];exact (Nat.mul_le_mul m m).trans_eq (by ring))
  have sub : (S.filter fun i => Near K T ((D i).z j) ((D i).v l))⊆U.biUnion F := by
    intro i v
    obtain ⟨a,b⟩ := mem_filter.mp v
    obtain ⟨x,s,y,t,u,f,z⟩ := cover k p (g.1.1.1 i a) b
    exact mem_biUnion.mpr ⟨(x,y),mem_filter.mpr ⟨mem_product.mpr ⟨s,t⟩,u,f⟩,mem_filter.mpr ⟨a,z⟩⟩
  apply ((card_le_card sub).trans card_biUnion_le).trans
  apply le_trans _ (Nat.mul_le_mul_right _ h)
  rw [← smul_eq_mul]
  apply sum_le_card_nsmul
  rintro ⟨a,b⟩ v
  obtain ⟨u,f⟩ := (mem_filter.mp v).2
  change 0<b at u
  change a≤8*b at f
  apply (interval g w d (by omega : 48*a≤b*2^9) u (-(↑(24*b*R:ℕ):ℤ)) (48*b*R)).trans
  apply Nat.add_le_add_right
  apply Nat.div_le_of_le_mul
  linarith only [Nat.zero_le (b*R)]
#print axioms count
end
end GuardDualFuture
