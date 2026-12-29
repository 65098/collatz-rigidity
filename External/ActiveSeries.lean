-- Lean 4.30.0-rc2 with Mathlib, AdjacentSmall and SummitTree.
import ActiveBranch
namespace ActiveWalk
open SummitTree CrossScale Clock24 ChargeLanding OddCharge PrimitiveRoots FloorUnion WordCover Classical
noncomputable section

def tree (f : S → ℝ) : ℕ → S → ℝ
| 0 => f
| n+1 => mean (tree f n)
theorem nonneg {f : S → ℝ} (u : ∀ s, 0≤f s) (n : ℕ) (s : S) : 0≤tree f n s := by
  induction n generalizing s with
  | zero => exact u s
  | succ n ih => rw [tree,mean];exact div_nonneg (add_nonneg (ih _) (ih _)) (by norm_num)
theorem debit (s : S) : Summable (fun n => tree price n s) := by
  obtain ⟨V,h⟩ := capital
  apply summable_of_sum_range_le (c:=V s) (fun n => nonneg (fun a => by
    unfold price;split;exact le_rfl;exact (pow_pos rp _).le) n s)
  intro n
  induction n generalizing s with
  | zero => simpa using (h s).1
  | succ n ih =>
    rw [Finset.sum_range_succ']
    simp only [tree,mean,div_eq_mul_inv,← Finset.sum_mul,Finset.sum_add_distrib]
    rw [← div_eq_mul_inv]
    have a := (h s).2
    unfold mean at a
    linarith [ih (L s),ih (R s)]

def index (a : Arm) (m i : ℕ) := a.p+odds (val a i) m
def near (K m : ℕ) (a b : Arm) (i : ℕ) := miss a b m i ∧
    (index a m i-index b m i)+(index b m i-index a m i)≤K
def frac (K m : ℕ) (a b : Arm) := (tally (near K m a b) (2^m) : ℝ)/2^m
def flag (K : ℕ) (s : S) : ℝ := if s≠dead ∧ s.1≤K then 1 else 0
theorem sym (K m : ℕ) (a b : Arm) : frac K m a b=frac K m b a := by
  have e : near K m a b=near K m b a := by
    funext i;apply propext
    simp only [near,miss]
    rw [Nat.add_comm (index a m i-_)]
    simp only [eq_comm (a:=run (val a i) m),eq_comm (a:=a.p+odds (val a i) m)]
  unfold frac;rw [e]
theorem stepFrac (K m : ℕ) (a b : Arm) :
    frac K (m+1) a b=(frac K m (step a 0) (step b 0)+frac K m (step a 1) (step b 1))/2 := by
  have e (u : Arm) (i v : ℕ) : index u (m+1) (2*i+v)=index (step u v) m i := by
    unfold index
    rw [Nat.add_comm m 1,splitOdds]
    simp only [run,odds,Nat.zero_add,(valStep u i v).1,(valStep u i v).2]
    exact (Nat.add_assoc ..).symm
  have j (v : ℕ) : (fun i => near K (m+1) a b (2*i+v))=near K m (step a v) (step b v) := by
    funext i;simp only [near,e,branch]
  unfold frac;rw [Nat.pow_succ',interleave,j,j,Nat.cast_add,pow_succ,← div_div,add_div]
theorem fracEq (K m : ℕ) (a b : Arm) (s : S) (p : Rep a b s) :
    frac K m a b=tree (flag K) m s := by
  induction m generalizing a b s with
  | zero =>
    rcases s with ⟨h,c⟩
    obtain ⟨k,y⟩ := p
    simp only at k y
    have q : (¬(a.x=b.x ∧ a.p=b.p) ∧ (a.p-b.p)+(b.p-a.p)≤K) ↔
        ((h,c)≠dead ∧ h≤K) := by
      simp only [dead,ne_eq,Prod.mk.injEq]
      by_cases z : h=0
      · subst h;rw [pow_zero,one_mul] at y;omega
      · omega
    simp only [frac,tally,bill,bit,near,index,miss,run,odds,val,tree,flag,pow_zero,mul_zero,
      Nat.add_zero,Nat.zero_add,div_one,q]
    split <;> simp
  | succ m ih =>
    have j (i : ℕ) : frac K m (step a i) (step b i)=
        tree (flag K) m (if val a i%2=0 then L s else R s) := by
      rcases advance p i with d|d
      · exact ih _ _ _ d
      · rw [sym];exact ih _ _ _ d
    rw [stepFrac,j,j,tree,mean]
    by_cases u : val a 0%2=0
    · rw [if_pos u,if_neg ((flip a).mp u)]
    · rw [if_neg u,if_pos (by have := flip a;omega : val a 1%2=0),add_comm]

def rate (K n : ℕ) := (tally (AdjacentSmall.active K n) (2^n) : ℝ)/2^n
theorem event (K n : ℕ) : rate K n=tree (flag K) n (0,1) := by
  have p : Rep ⟨0,0⟩ ⟨1,0⟩ (0,1) := by simp [Rep]
  have e : AdjacentSmall.active K n=near K n ⟨0,0⟩ ⟨1,0⟩ := by
    funext i;simp [AdjacentSmall.active,AdjacentSmall.gap,SummitResidue.Bad,near,miss,index,val,
      Nat.add_comm 1]
  unfold rate;rw [e];exact fracEq K n _ _ _ p
theorem bound (K n : ℕ) (s : S) : r^K*tree (flag K) n s ≤ tree price n s := by
  induction n generalizing s with
  | zero =>
    by_cases e : s=dead
    · subst s;simp [tree,flag,price]
    simp only [tree,flag,price,e,if_false,ne_eq,not_false_eq_true,true_and]
    split
    · rw [mul_one];exact pow_le_pow_of_le_one rp.le (by norm_num [r]) (by assumption)
    · rw [mul_zero];exact (pow_pos rp _).le
  | succ n ih => simp only [tree,mean];linarith [ih (L s),ih (R s)]
theorem weighted (K : ℕ → ℕ) :
    Summable (fun n => r^(K n)*rate (K n) n) := by
  apply Summable.of_nonneg_of_le (fun n => by unfold rate r;positivity) _ (debit (0,1))
  intro n;rw [event];exact bound _ _ _
theorem fixed (K : ℕ) : Summable (fun n => rate K n) := by
  have e := (weighted (fun _ => K)).mul_left ((r^K)⁻¹)
  simpa only [← mul_assoc,inv_mul_cancel₀ (pow_pos rp K).ne',one_mul] using e
theorem shiftedFixed (K : ℕ) :
    Summable (fun m : ℕ => (tally (AdjacentSmall.active K (m+1)) (2^(m+1)) : ℝ)/2^(m+1)) :=
  (summable_nat_add_iff 1).mpr (fixed K)
#print axioms debit
#print axioms event
#print axioms weighted
#print axioms shiftedFixed
end
end ActiveWalk
