import Q1Clock

/-! Counted synchronisation is a cylinder event. The transfer charges
    exceptional *sources*, never an independent product of two samples. -/
noncomputable section
open Finset Filter Topology
namespace RankAudit.Clock
open scoped Classical

theorem advance (x t v : ℕ) :
    step (x + 2^(t+1)*v) = step x + 2^t*(3^(x%2)*v) ∧
    (x + 2^(t+1)*v)%2 = x%2 := by
  rw [pow_succ',Nat.mul_assoc]
  have e : (x + 2*(2^t*v))%2=x%2 := by omega
  refine ⟨?_,e⟩
  unfold step
  rw [e]
  by_cases p : x%2=0
  · simp only [p,if_true,pow_zero,one_mul]
    rw [Nat.add_mul_div_left _ _ Nat.zero_lt_two]
  have p' : x%2=1 := by omega
  simp only [p',Nat.one_ne_zero,if_false,pow_one]
  rw [show 3*(x+2*(2^t*v))+1 = (3*x+1)+2*(2^t*(3*v)) by ring,
      Nat.add_mul_div_left _ _ Nat.zero_lt_two]

theorem lift_run (t x v : ℕ) :
    run (x+2^t*v) t = run x t + 3^(clock x t)*v ∧
    clock (x+2^t*v) t = clock x t := by
  induction t generalizing x v with
  | zero => simp [run,clock]
  | succ t ih =>
    obtain ⟨e,f⟩ := advance x t v
    obtain ⟨a,b⟩ := ih (step x) (3^(x%2)*v)
    simp only [run, Function.iterate_succ_apply, clock, e,f] at *
    exact ⟨by rw [a,pow_add];ring, by rw [b]⟩

theorem lift_sync (t h x z v : ℕ) :
    Sync (x+2^t*(3^h*v)) (z+2^t*v) t h ↔ Sync x z t h := by
  unfold Sync
  rw [(lift_run _ _ _).1,(lift_run _ _ _).1,(lift_run _ _ _).2,(lift_run _ _ _).2]
  by_cases a : clock z t = clock x t + h
  · rw [a,pow_add,mul_assoc]
    simp
  · simp [a]

def badAdd (t : ℕ) := (range (2^t)).filter fun z => ¬ Sync z (z+2) t 0
def badDiv (t : ℕ) := (range (2^t)).filter fun z => ¬ Sync (3*z) z t 1

theorem add_iff (x t : ℕ) : x%2^t ∈ badAdd t ↔ ¬Sync x (x+2) t 0 := by
  have ht : x%2^t<2^t := Nat.mod_lt _ (by positivity)
  have h := lift_sync t 0 (x%2^t) (x%2^t+2) (x/2^t)
  rw [pow_zero,one_mul,Nat.mod_add_div,add_right_comm,Nat.mod_add_div] at h
  simp only [badAdd,mem_filter,mem_range,ht,true_and,h]

theorem div_iff (x t : ℕ) (m : 3 ∣ x) :
    (x/3)%2^t ∈ badDiv t ↔ ¬Sync x (x/3) t 1 := by
  have ht : (x/3)%2^t<2^t := Nat.mod_lt _ (by positivity)
  have h := lift_sync t 1 ((3:ℕ)*((x/3)%2^t)) ((x/3)%2^t) ((x/3)/2^t)
  rw [pow_one,mul_left_comm (2^t) 3,← mul_add,Nat.mod_add_div,Nat.mul_div_cancel' m] at h
  simp only [badDiv,mem_filter,mem_range,ht,true_and,h]

def high (T : Finset ℕ) (y l : ℕ) := T \ early T y l
def addLoss (T : Finset ℕ) (y t l : ℕ) :=
  (high T y l).filter (fun x => x%2^t ∈ badAdd t)
def divLoss (T : Finset ℕ) (y t l : ℕ) :=
  (high T y l).filter (fun x => 3 ∣ x ∧ (x/3)%2^t ∈ badDiv t)

def charge (T : Finset ℕ) (y X d t l : ℕ) : ℕ :=
  2*(early T y l).card + (cap T X).card + (top T y d).card +
    (addLoss T y t l).card + (divLoss T y t l).card

theorem budget (y X b d t l : ℕ) (hy : y%2=1) (ht : t ≤ l) :
    let T := tree y X b d
    (breaks T).card + (holes T).card ≤ charge T y X d t l := by
  let T := tree y X b d
  have j : breaks T ⊆ (early T y l ∪ cap T X) ∪ addLoss T y t l := by
    intro x h
    obtain ⟨hx,out⟩ := mem_filter.mp h
    obtain ⟨_,par,r,rb,rd,hr⟩ := mem_tree.mp hx
    by_cases a : x ∈ early T y l
    · exact mem_union_left _ (mem_union_left _ a)
    have tr : t ≤ r := ht.trans (le_of_not_gt
      (fun k => a (mem_filter.mpr ⟨hx,r,k,hr⟩)))
    by_cases c : X < x+2
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hx,c⟩))
    refine mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hx,a⟩,(add_iff x t).mpr ?_⟩)
    intro m
    have z := transfer par (by omega) hy hr tr m
    exact out (mem_tree.mpr ⟨by omega,by omega,r,rb,rd,z⟩)
  have k : holes T ⊆ (early T y l ∪ top T y d) ∪ divLoss T y t l := by
    intro x h
    obtain ⟨hx,p,out⟩ := mem_filter.mp h
    obtain ⟨xb,par,r,rb,rd,hr⟩ := mem_tree.mp hx
    by_cases a : x ∈ early T y l
    · exact mem_union_left _ (mem_union_left _ a)
    have tr : t ≤ r := ht.trans (le_of_not_gt
      (fun m => a (mem_filter.mpr ⟨hx,r,m,hr⟩)))
    by_cases c : r = d
    · subst r
      exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hx,hr⟩))
    refine mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hx,a⟩,p,(div_iff x t p).mpr ?_⟩)
    intro m
    have z := transfer par (by omega) hy hr tr m
    exact out (mem_tree.mpr ⟨by omega,by omega,r+1,by omega,by omega,z⟩)
  have u := ((card_le_card j).trans (card_union_le _ _)).trans
    (Nat.add_le_add (card_union_le _ _) le_rfl)
  have v := ((card_le_card k).trans (card_union_le _ _)).trans
    (Nat.add_le_add (card_union_le _ _) le_rfl)
  change (breaks T).card + (holes T).card ≤ charge T y X d t l
  unfold charge
  omega

def shell (Y X b d : ℕ) : Window where
  targets := (Ico Y (2*Y)).filter fun y => y%2=1 ∧ ¬ 3 ∣ y
  rows := fun y => tree y X b d

theorem shell_odd {Y X b d y : ℕ} (hy : y ∈ (shell Y X b d).targets) : y%2=1 :=
  (mem_filter.mp hy).2.1

def paid (Y X b d t l : ℕ) : ℝ :=
  (shell Y X b d).cost fun y => charge (tree y X b d) y X d t l

theorem shell_bound (Y X b d t l P : ℕ) (ht : t ≤ l)
    (hg : (shell Y X b d).Good P) :
    let w := shell Y X b d
    w.err (fun y => w.r y - 2/3) ≤ w.smoothCost P + w.zeroCost + paid Y X b d t l := by
  let w := shell Y X b d
  refine (w.rank_thirds P hg).trans (add_le_add le_rfl ?_)
  unfold Window.breakCost Window.holeCost
  rw [← Window.cost_add]
  apply Window.cost_mono
  intro y hy
  have e := budget y X b d t l (shell_odd hy) ht
  change ((breaks (tree y X b d)).card : ℝ) + (holes (tree y X b d)).card ≤
    (charge (tree y X b d) y X d t l : ℝ)
  exact_mod_cast e

#print axioms lift_sync
#print axioms budget
#print axioms shell_bound
end RankAudit.Clock
