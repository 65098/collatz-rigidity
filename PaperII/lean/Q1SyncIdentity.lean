import Q1SyncSurvival
import Q1LowTransfer

/-! Integer cylinder identity, with the odd departure clock included in synchronization. -/
noncomputable section
open Finset
open scoped Classical
namespace Q1Sync
open SummitTree ActiveWalk

theorem weight_symm (a b : Arm) (t : ℕ) : weight a b t = weight b a t := by
  have e : miss a b t = miss b a t := by
    funext z
    apply propext
    unfold miss
    rw [eq_comm (a:=CrossScale.run (val a z) t),eq_comm (a:=a.p + _)]
  unfold weight
  rw [e]

/-- An exact identity, including at time zero and at the absorbing state. -/
theorem relative (t : ℕ) (a b : Arm) (s : S) (p : Rep a b s) :
    (weight a b t : ℝ) / 2^t = tree live t s := by
  induction t generalizing a b s with
  | zero =>
    rcases s with ⟨h,c⟩
    obtain ⟨k,y⟩ := p
    simp only at k y
    have f : (a.x = b.x ∧ a.p = b.p) ↔ (h,c) = dead := by
      simp only [dead,Prod.mk.injEq]
      by_cases e : h=0
      · subst h; rw [pow_zero,one_mul] at y; omega
      · omega
    rw [base,tree]
    simp only [f, pow_zero, div_one,live]
    split <;> simp
  | succ t ih =>
    have child (i : ℕ) :
        (weight (step a i) (step b i) t : ℝ) / 2^t =
          tree live t (if val a i%2=0 then L s else R s) := by
      rcases advance p i with l|r
      · exact ih _ _ _ l
      · rw [weight_symm]; exact ih _ _ _ r
    rw [fork,Nat.cast_add,pow_succ,← div_div,add_div,child,child,tree,mean]
    by_cases u : val a 0%2=0
    · rw [if_pos u,if_neg ((flip a).mp u)]
    · rw [if_neg u,if_pos (by have := flip a;omega : val a 1%2=0),add_comm]

theorem count (P : ℕ → Prop) [DecidablePred P] (N : ℕ) :
    ((range N).filter P).card = PrimitiveRoots.tally P N := by
  rw [card_filter, PrimitiveRoots.tally]
  induction N with
  | zero => simp [OddCharge.bill]
  | succ n ih =>
    rw [sum_range_succ,OddCharge.bill,ih]
    by_cases p : P n <;> simp [WordCover.bit,p]

open RankAudit.Clock in
theorem actual (x t : ℕ) : run x t = CrossScale.run x t ∧ clock x t = Clock24.odds x t := by
  induction t with
  | zero => exact ⟨rfl,rfl⟩
  | succ t ih =>
    obtain ⟨a,b⟩ := compose x t 1
    rw [a,b,CrossScale.run,Clock24.odds,ih.1,ih.2]
    exact ⟨rfl,by rw [clock,clock,add_zero]⟩

def bad (t h c : ℕ) :=
  (range (2^t)).filter fun z => ¬ RankAudit.Clock.Sync (c + 3^h*z) z t h
def proportion (t : ℕ) (E : Finset ℕ) : ℝ := (E.card : ℝ) / 2^t

theorem pairing (t h c z : ℕ) :
    (¬ RankAudit.Clock.Sync (c+3^h*z) z t h) ↔ miss ⟨0,0⟩ ⟨c,h⟩ t z := by
  simp only [RankAudit.Clock.Sync,(actual _ _).1,(actual _ _).2,miss,SummitTree.val,pow_zero,one_mul,
    zero_add]
  rw [eq_comm (a:=CrossScale.run (c+3^h*z) t),Nat.add_comm _ h]

theorem exact_bad (t h c : ℕ) :
    proportion t (bad t h c) = tree live t (h,c) := by
  have eq : (bad t h c).card = weight ⟨0,0⟩ ⟨c,h⟩ t := by
    unfold bad weight
    rw [count]
    exact congrArg (fun P => PrimitiveRoots.tally P (2^t))
      (funext fun z => propext (pairing t h c z))
  rw [proportion,eq]
  exact relative t _ _ _ (by simp [Rep])

theorem add_eq (t : ℕ) : RankAudit.Clock.badAdd t = bad t 0 2 := by
  ext z
  simp only [RankAudit.Clock.badAdd,bad,mem_filter,pow_zero,one_mul,RankAudit.Clock.Sync]
  rw [Nat.add_comm 2 z,add_zero,add_zero,eq_comm (a:=RankAudit.Clock.run z t),
    eq_comm (a:=RankAudit.Clock.clock (z+2) t)]

theorem div_eq (t : ℕ) : RankAudit.Clock.badDiv t = bad t 1 0 := by
  simp [RankAudit.Clock.badDiv,bad]

#print axioms relative
#print axioms exact_bad
#print axioms add_eq
#print axioms div_eq
end Q1Sync
