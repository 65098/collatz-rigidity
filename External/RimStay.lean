import RimJump
namespace RimStay
open Finset Classical CrossScale StreamClock StreamRare StreamPush StreamCost
noncomputable section
variable {P : ℕ → Prop} {m N t x L d : ℕ} {S : Finset ℕ}

def safe (N t x : ℕ) := ∀ i ≤ t, run x i < N
def stay (P : ℕ → Prop) (N t x : ℕ) := P x ∧ safe N t x
def closed (P : ℕ → Prop) (m N : ℕ) :=
  ∀ y, P y → 2^(4*m) ≤ y ∧ (T y < N → P (T y))

theorem shift (c : closed P m N) (v : stay P N (t+1) x) : stay P N t (T x) := by
  have a := v.2 1 (by omega)
  refine ⟨(c x v.1).2 a,?_⟩
  intro i u
  have f := v.2 (1+i) (by omega)
  rw [Clock24.shifted] at f
  exact f

theorem persist (c : closed P m N) {i : ℕ} (v : stay P N t x)
    (w : i+L ≤ t) : stay P N L (run x i) := by
  induction i generalizing t x with
  | zero => exact ⟨v.1,fun j a => v.2 j (by omega)⟩
  | succ i ih =>
    cases t with
    | zero => omega
    | succ t =>
      rw [Nat.add_comm i 1,Clock24.shifted]
      exact ih (shift c v) (by omega)

theorem push (p : 1≤m) (c : closed P m N)
    (v : ∀ x ∈ S, stay P N t x) (u : ∀ x ∈ S, run x t < L) :
    amount S ≤ amount (box P 0 L) + t*tail m := by
  induction t generalizing S with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,add_zero]
    exact mono fun x a => mem_filter.mpr ⟨mem_Ico.mpr ⟨Nat.zero_le _,u x a⟩,(v x a).1⟩
  | succ t ih =>
    have r : ∀ y ∈ S.image T, stay P N t y := by
      intro y a
      obtain ⟨x,b,rfl⟩ := mem_image.mp a
      exact shift c (v x b)
    have s : ∀ y ∈ S.image T, run y t < L := by
      intro y a
      obtain ⟨x,b,rfl⟩ := mem_image.mp a
      have f := u x b
      rw [Nat.add_comm t 1,Clock24.shifted] at f
      exact f
    have e := StreamPush.step (S:=S) (B:=S.image T) p (fun x a => (c x (v x a).1).1)
      (fun _ a => mem_image_of_mem T a)
      (fun y a => (Nat.two_pow_pos _).trans_le (c y (r y a).1).1)
    rw [Nat.cast_succ]
    linarith only [e,ih r s]

theorem massBound (p : 1≤m) (a : 5000*m ≤ d) (n : 2^d ≤ N) (c : closed P m N) :
    amount (box (stay P N (2000*m)) (low d m) (high d m)) ≤
      2000*m*tail m + 2*costAll m := by
  let L := low d m
  let U := high d m
  let t := 2000*m
  let Q := stay P N t
  let A := box Q 0 U
  let R := A.filter fun x => run x t < L
  have g : A ⊆ R ∪ rare t L U := by
    intro x v
    by_cases h : run x t < L
    · exact mem_union_left _ (mem_filter.mpr ⟨v,h⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨mem_range.mpr (mem_Ico.mp (mem_filter.mp v).1).2,
      le_of_not_gt h⟩)
  have e := push (t:=t) (S:=R) (L:=L) p c
    (fun _ v => (mem_filter.mp (mem_filter.mp v).1).2) (fun _ v => (mem_filter.mp v).2)
  have j : box P 0 L ⊆ box Q 0 L ∪ RimJump.jump d m N := by
    intro x v
    obtain ⟨b,u⟩ := mem_filter.mp v
    by_cases w : safe N t x
    · exact mem_union_left _ (mem_filter.mpr ⟨b,u,w⟩)
    unfold safe at w
    push Not at w
    exact mem_union_right _ (mem_filter.mpr ⟨mem_range.mpr (mem_Ico.mp b).2,w⟩)
  have l : L ≤ U := Nat.pow_le_pow_right (by decide) (by omega)
  have f : box Q 0 L ∪ box Q L U = A := by
    ext x
    simp only [A,box,mem_filter,mem_union,mem_Ico]
    grind
  have o : Disjoint (box Q 0 L) (box Q L U) := by
    apply disjoint_left.mpr
    intro x b y
    exact (mem_Ico.mp (mem_filter.mp b).1).2.not_ge (mem_Ico.mp (mem_filter.mp y).1).1
  have z : amount A = amount (box Q 0 L)+amount (box Q L U) := by
    rw [←f];exact sum_union o
  have f₁ := (mono g).trans (join ..)
  have f₂ := (mono j).trans (join ..)
  unfold t at *
  push_cast at e
  linarith only [e,z,f₁,f₂,StreamRare.upper p a,RimJump.total p a n]
#print axioms massBound
end
end RimStay
