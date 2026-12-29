-- Lean 4.30.0-rc2. Transport ForestLateAutomatic.window and GuardDualPass.passage
-- to arbitrary pairs of rows with a single, protected common output.
import StripLooseRect
import GuardLinkRect
namespace StripLooseFar
open GuardLinkScale GuardDualTable GuardDualFuture ForestGateFamily ForestLateScale
open GuardLinkRect CrossScale GateTest Finset Classical FloorVisits IslandPortGateDest
open StripLooseConflict ForestLateAutomatic
noncomputable section
variable {n : ℕ}
theorem pass {P L z v : ℕ} (g : ¬Near P L z v)
    {B x y t u : ℕ} (l : Landing B z x t) (r : Landing B v y u)
    (a : 0<t) (b : 0<u) (e : t≤L) (f : u≤L) (c : P*max t u≤B) :
    B<2*P*(x-y) ∨ B<2*P*(y-x) := by
  have s : ¬Close P x y := by
    intro z
    apply g
    refine ⟨t,e,u,f,fun i v => ?_,fun i v => ?_,?_⟩
    · exact (Nat.mul_le_mul_left _ (le_max_left ..)).trans (c.trans (l.2.2 i v).le)
    · exact (Nat.mul_le_mul_left _ (le_max_right ..)).trans (c.trans (r.2.2 i v).le)
    rw [l.1,r.1];exact z
  have p := highSide l a
  have q := highSide r b
  unfold Close at s
  by_cases z : P*y≤(P+1)*x
  · have w : (P+1)*y<P*x := lt_of_not_ge (fun m => s ⟨m,z⟩)
    left
    linarith only [w,q,Nat.mul_le_mul_left P (show x≤x-y+y by omega)]
  right
  linarith only [lt_of_not_ge z,p,Nat.mul_le_mul_left P (show y≤y-x+x by omega)]


theorem window {K L m : ℕ} {F G : Data n} (a : 2^128≤n) (d : Ok F) (d0 : Ok G)
    {j l : Fin (n+1)} (f : ¬Near K L (F.z j) (G.v l)) (e : m≤L)
    (b : 2^m*(2*(K*L))≤2^(height n-1))
    {t u : ℕ} (p : t≤m) (q : u≤m) :
    run (F.z j) t+L < run (G.v l) u ∨ run (G.v l) u+L < run (F.z j) t := by
  obtain ⟨r,s,_⟩ := IslandPortGateNormal.shape (n:=n) (by omega)
  have high {F : Data n} (d : Ok F) {x y i : ℕ} (k : Fin (n+1)) (v : X F k≤x) (g : Landing (2^height n) x y i)
      (z : ℕ) (w : z≤m) : 2*(K*L)≤run y z := by
    obtain ⟨o,s0,_⟩ := d.2 k
    have low := (mem_filter.mp (StripGateDual.edgeOf (mem_filter.mp s0).1)).2.1
    have ip : 0 < i := by
      by_contra! l0
      have d0 := g.1.trans_le g.2.1
      rw [Nat.eq_zero_of_le_zero l0,run] at d0
      exact (Nat.pow_lt_pow_right (by decide : 1<2)
        (show height n<F.h k by have := o.1; unfold height; omega)).not_ge (low.trans (v.trans d0))
    have hi := highSide g ip
    have eq : 2^(height n-1)*2 = 2^height n := by
      rw [← pow_succ,Nat.sub_add_cancel (show 1≤height n by omega)]
    exact floor (b.trans (by omega)) w
  have left := high d j le_rfl (d.2 j).2.2.1
  have right := high d0 l (Nat.le_succ _) (d0.2 l).2.2.2.1
  apply GuardDualDistance.wide (show K*L≤run (F.z j) t by have := left t p; omega)
    (show K*L≤run (G.v l) u by have := right u q; omega)
  intro v
  apply f
  exact ⟨t,p.trans e,u,q.trans e,
    fun i g => (Nat.mul_le_mul_left K (p.trans e)).trans (by have := left i (by omega); omega),
    fun i g => (Nat.mul_le_mul_left K (q.trans e)).trans (by have := right i (by omega); omega),v⟩


theorem protect {F X Y : Data n} (a : 2^128≤n) (w : Clear F) (u : Ok X) (v : Ok Y)
    {i : Col n} {A : Anchor n} (e : GuardDualSlope.out X A.r A.side=GuardDualSlope.out F i A.side)
    (f : GuardDualSlope.out Y A.s A.side=GuardDualSlope.out F i A.side) {j k : Col n}
    (d : Offset A j k 14 X Y) : Protected n (X.z j) (Y.v k) := by
  have b := fun t l => cross w u v e f d (t:=t) l
  have c := ((u.2 j).2.2.2.2.2.2).1
  have q := ((v.2 k).2.2.2.2.2.2).2
  obtain ⟨p,h,r⟩ := ForestLateFree.budget a
  refine ⟨c,q,b,fun _ x _ y => window a u v (b _ p) h r x y,?_⟩
  intro t l B x y m k t1 t2 xm yk m1 k1 bound
  refine ⟨by rw [← t1.1];exact (WordCover.reach _ _).mp c,
    by rw [← t2.1];exact fun z => q ((WordCover.reach _ _).mpr z),?_⟩
  rw [pow_succ']
  exact pass (b t l) t1 t2 xm yk m1 k1 bound
#print axioms protect
end
end StripLooseFar
