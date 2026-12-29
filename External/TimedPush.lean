import StreamGoal
namespace TimedPush
open Finset Classical CrossScale StreamEdge StreamCost StreamPush
noncomputable section
variable {k t j B L N : ℕ} {S : Finset ℕ}

def avoids (B j x : ℕ) := ∀ i ≤ j, B < run x i
def stock (B j L : ℕ) := amount (box (avoids B j) 0 L)
def bandMass (B j L N : ℕ) := amount (box (avoids B j) L N)
def fee (k t L N : ℕ) := (t:ℝ)*tail k + amount (rare t L N)

theorem start {x : ℕ} (a : avoids B j x) : B < x := a 0 (Nat.zero_le _)

theorem shift {x r : ℕ} (a : avoids B j x) (l : t+r ≤ j) :
    avoids B r (run x t) := by
  intro i w
  rw [←Clock24.shifted]
  exact a _ (by omega)

theorem iterate (q : 1≤k) (p : 2^(4*k) ≤ B) (r : ∀ x ∈ S, avoids B (j+t) x)
    (w : ∀ x ∈ S, run x t < L) :
    amount S ≤ stock B j L + (t:ℝ)*tail k := by
  induction t generalizing S with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,add_zero]
    exact mono fun x u => mem_filter.mpr ⟨mem_Ico.mpr ⟨Nat.zero_le _,w x u⟩,r x u⟩
  | succ t ih =>
    have a (x) (u : x ∈ S.image T) : avoids B (j+t) x := by
      obtain ⟨y,v,rfl⟩ := mem_image.mp u
      exact shift (t:=1) (r y v) (by omega)
    have b (x) (u : x ∈ S.image T) : run x t < L := by
      obtain ⟨y,v,rfl⟩ := mem_image.mp u
      have f := w y v
      rw [Nat.add_comm t 1,Clock24.shifted] at f
      exact f
    have e := step (S:=S) (B:=S.image T) q (fun x u => p.trans (start (r x u)).le)
      (fun x u => mem_image_of_mem T u) (fun x u => (Nat.zero_le _).trans_lt (start (a x u)))
    push_cast
    linarith only [e,ih a b]

theorem push (q : 1≤k) (p : 2^(4*k) ≤ B) (j t L N : ℕ) :
    stock B (j+t) N ≤ stock B j L + fee k t L N := by
  let A := box (avoids B (j+t)) 0 N
  let R := A.filter fun x => run x t < L
  have f : A ⊆ R ∪ rare t L N := by
    intro x a
    by_cases v : run x t < L
    · exact mem_union_left _ (mem_filter.mpr ⟨a,v⟩)
    exact mem_union_right _ (mem_filter.mpr
      ⟨mem_range.mpr (mem_Ico.mp (mem_filter.mp a).1).2,le_of_not_gt v⟩)
  have i := iterate (S:=R) (j:=j) (L:=L) (t:=t) q p
    (fun x a => (mem_filter.mp (mem_filter.mp a).1).2) (fun x a => (mem_filter.mp a).2)
  apply ((mono f).trans (join ..)).trans
  rw [fee,←add_assoc]
  exact add_le_add i le_rfl

theorem split (d : L ≤ N) (B j : ℕ) :
    stock B j N = stock B j L + bandMass B j L N := by
  have s : box (avoids B j) 0 N = box (avoids B j) 0 L ∪ box (avoids B j) L N := by
    ext x
    simp only [box,mem_filter,mem_Ico,mem_union]
    grind
  have e : Disjoint (box (avoids B j) 0 L) (box (avoids B j) L N) := by
    simp only [disjoint_left,box,mem_filter,mem_Ico]
    grind
  unfold stock bandMass amount
  exact s ▸ sum_union e

theorem later {i : ℕ} (a : i ≤ j) : bandMass B j L N ≤ bandMass B i L N := by
  apply mono
  intro x u
  obtain ⟨v,g⟩ := mem_filter.mp u
  exact mem_filter.mpr ⟨v,fun r w => g _ (w.trans a)⟩

theorem telescope (q : 1≤k) (p : 2^(4*k) ≤ B) (d : L ≤ N) (r t : ℕ) :
    stock B (r*t) L + r*bandMass B (r*t) L N ≤ stock B 0 L + r*fee k t L N := by
  induction r with
  | zero => simp
  | succ r ih =>
    have e := push q p (r*t) t L N
    rw [split d] at e
    have g := later (B:=B) (L:=L) (N:=N) (Nat.le_add_right (r*t) t)
    rw [Nat.succ_mul,Nat.cast_succ]
    linarith only [e,ih,mul_le_mul_of_nonneg_left g (Nat.cast_nonneg (α:=ℝ) r)]
#print axioms telescope
end
end TimedPush
