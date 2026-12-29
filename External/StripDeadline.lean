-- Lean 4.30.0-rc2. A deadline and a high-gap mass certificate at a single selected extension.
import StripVolume
namespace StripDeadline
open ActiveWalk StripWidths StripVolume StripRegular GuardRankNoise ForestReturn IslandPortReturn Classical
open CrossScale Clock24 ChargeLanding PrimitiveRoots SummitTree
noncomputable section

theorem item (D : Budget) (K n : ℕ) (s : S) :
    K*tree live n s≤(K:ℝ)*tree (flag K) n s+height D s := by
  induction n generalizing s with
  | zero => rw [tree,tree];unfold height;linarith [raw K s,D.free s]
  | succ n ih =>
    have t := stable D s
    rw [tree,tree,mean,mean]
    unfold mean at t
    linarith only [t,ih (L s),ih (R s)]

def span (i H : ℕ) := (H-i).sqrt+1
theorem deadline (D : Budget) {i x : ℕ} {s : S} (p : front i x s) (H : ℕ) :
    volume DepthPool.pool i x H≤29*span i H*height D s := by
  let K := span i H
  have a : 1≤K := Nat.succ_pos _
  have b : (1:ℝ)≤K := by exact_mod_cast a
  have d : ((H-i:ℕ):ℝ) ≤ (K:ℝ)^2 := by
    rw [pow_two]
    exact_mod_cast (Nat.lt_succ_sqrt (H-i)).le
  have v : 0≤height D s := add_nonneg (Nat.cast_nonneg _) (D.free s)
  apply (reindex _ _ _ _ _ (liveFlag p)).trans
  apply le_of_mul_le_mul_left _ (show 0<(K:ℝ) by linarith)
  rw [Finset.mul_sum]
  apply le_trans (Finset.sum_le_sum (fun n _ => item D K n s))
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  have y := mul_le_mul_of_nonneg_left (budget D s K (H-i)) (Nat.cast_nonneg (α:=ℝ) K)
  have z := mul_le_mul_of_nonneg_right d v
  have j := mul_le_mul_of_nonneg_right b (mul_nonneg (Nat.cast_nonneg (α:=ℝ) K) v)
  change _ ≤ (K:ℝ)*(29*K*height D s)
  linarith only [y,z,j]

theorem digit (x i r : ℕ) : arm (x+2^i*r) (i+1)=step (arm x i) r := by
  have b := DeepFork.shadow x r i
  unfold arm
  rw [odds,run,b.1,b.2]
  rfl

theorem cheap (D : Budget) {h x : ℕ} {s : S} (p : front h x s) (w : ℕ) :
    ∃ r<2^w, ∃ t, front (h+w) (x+2^(h+1)*r) t ∧ height D t ≤ height D s := by
  induction w generalizing h x s with
  | zero => exact ⟨0,by decide,s,by simpa using p,le_rfl⟩
  | succ w ih =>
    obtain ⟨u,v,l,q,k⟩ := stepPair _ _ _ p
    have z : height D u+height D v≤2*height D s := by
      have j := stable D s;unfold mean at j
      rcases k with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> linarith
    have o : ∃ d<2, ∃ y, front (h+1) (x+2^(h+1)*d) y ∧ height D y≤height D s := by
      by_cases a : height D u≤height D s
      · refine ⟨0,by decide,u,?_,a⟩
        unfold front;rw [Nat.add_right_comm x _ 1,digit,digit];exact l
      refine ⟨1,by decide,v,?_,by linarith⟩
      unfold front;rw [Nat.add_right_comm x _ 1,digit,digit];exact q
    obtain ⟨d,m,y,f,g⟩ := o
    obtain ⟨r,b,t,a,e⟩ := ih f
    refine ⟨2*r+d,by rw [pow_succ];omega,t,?_,e.trans g⟩
    rw [show h+(w+1)=h+1+w by omega,
      show x+2^(h+1)*(2*r+d)=x+2^(h+1)*d+2^(h+1+1)*r by rw [pow_succ 2 (h+1)];ring]
    exact a

def account (D : Budget) (h x : ℕ) := (D.B+2)*StripWidths.gap h x
def Excess (D : Budget) (h x w r : ℕ) (C : ℝ) := ∃ H,
    C < volume DepthPool.pool (h+w) (x+2^(h+1)*r) H ∧
    C < 29*span (h+w) H*account D h x ∧
    ∀ K : ℕ, C < 14*((K:ℝ)+1)*account D h x + volume (high K) (h+w) (x+2^(h+1)*r) H

theorem required (D : Budget) {C : ℝ} {h x w : ℕ}
    (a : Regular h x) (v : ForestMassGrid.Rich C w h x) :
    ∃ r<2^w, Excess D h x w r C := by
  obtain ⟨s,p,e,f,k⟩ := state a
  obtain ⟨r,l,t,q,z⟩ := cheap D p w
  obtain ⟨H,b⟩ := v r l
  have g : height D t≤account D h x := by
    unfold account;rw [← e];exact z.trans (scale D f k)
  refine ⟨r,l,H,b,b.trans_le ((deadline D q H).trans (mul_le_mul_of_nonneg_left g
    (by positivity))),?_⟩
  intro K
  apply b.trans_le
  apply (StripVolume.split _ _ _ K).trans
  exact add_le_add_left ((lowBound D q _ _).trans (mul_le_mul_of_nonneg_left g (by positivity))) _

#print axioms deadline
#print axioms cheap
#print axioms required
end
end StripDeadline
