import TreeBalance

/-!
Finite antichains in the tree stopped at the first hit of 1.
Remote cuts use odd-input depth. The inverse-mass bound is a hypothesis.
-/
namespace TreeAntichain
open Finset CrossScale Clock24 GateTest TreeBalance Filter Topology
noncomputable section

/-- Each point converges and its path through the first visit to 1 contains
no later member. The clock t here counts shortcut iterations. -/
def antichain (A : Finset ℕ) : Prop :=
  (∀ x ∈ A, 0 < x ∧ Converges x) ∧
  ∀ x ∈ A, ∀ t, x ∈ layer t → ∀ i ≤ t, run x i ∈ A → i = 0

theorem unique {x s t : ℕ} (a : x ∈ layer s) (b : x ∈ layer t) : s=t := by
  obtain ⟨p,h⟩ := (mem_layer x s).mp a
  obtain ⟨q,k⟩ := (mem_layer x t).mp b
  exact le_antisymm (le_of_not_gt fun u => h t u q) (le_of_not_gt fun u => k s u p)

theorem suffix {x i t : ℕ} (a : x ∈ layer t) (b : i ≤ t) :
    run x i ∈ layer (t-i) := by
  obtain ⟨p,h⟩ := (mem_layer x t).mp a
  rw [mem_layer, ←shifted, Nat.add_sub_of_le b]
  refine ⟨p,fun j u => ?_⟩
  rw [←shifted]
  exact h (i+j) (by omega)

theorem member {x t : ℕ} (a : x ∈ layer t) : 0 < x ∧ Converges x := by
  have p := ((mem_layer x t).mp a).1
  refine ⟨Nat.pos_of_ne_zero ?_, t, p⟩
  intro e
  subst x
  have z : run 0 t = 0 := by
    clear a p
    induction t with
    | zero => rfl
    | succ t h => rw [run,h]; rfl
  omega

theorem shortcut (t : ℕ) : antichain (layer t) := by
  refine ⟨fun _ h => member h, ?_⟩
  intro x a u h i k v
  have p := unique a h
  have q := unique (suffix h k) v
  omega

/-- A cut meets any first-hit path at most once, even when it starts outside the cut. -/
theorem path {A : Finset ℕ} (h : antichain A) {b t i j : ℕ}
    (a : b ∈ layer t) (u : i ≤ j) (w : j ≤ t)
    (p : run b i ∈ A) (q : run b j ∈ A) : i = j := by
  have e : run (run b i) (j-i) ∈ A := by
    rw [←shifted,Nat.add_sub_of_le u]
    exact q
  have := h.2 _ p _ (suffix a (u.trans w)) _ (Nat.sub_le_sub_right w i) e
  omega

private theorem count_add (x i j : ℕ) :
    odds x (i+j) = odds x i + odds (run x i) j := by
  induction j with
  | zero => simp [odds]
  | succ j h =>
    rw [←Nat.add_assoc,odds,h,shifted,odds,Nat.add_assoc]

/-- A finite subset of a fixed odd-depth layer, with only odd vertices. -/
theorem odd_level {A : Finset ℕ} {k : ℕ}
    (h : ∀ x ∈ A, x%2=1 ∧ ∃ t, x ∈ layer t ∧ odds x t=k) :
    antichain A := by
  constructor
  · intro x a
    obtain ⟨_,t,p,_⟩ := h x a
    exact member p
  intro x a t p i u q
  obtain ⟨o,s,b,c⟩ := h x a
  obtain ⟨_,r,d,e⟩ := h (run x i) q
  have m := unique b p
  have n := unique d (suffix p u)
  have l := count_add x i r
  rw [show i+r=s by omega,c,e] at l
  cases i with
  | zero => rfl
  | succ i =>
    have pos (j : ℕ) : 0 < odds x (j+1) := by
      induction j with
      | zero => simp [odds,run,o]
      | succ j ih => rw [odds]; omega
    have := pos i
    omega

/-- Depth counts odd inputs strictly before the first arrival at 1. -/
def far (k : ℕ) (A : Finset ℕ) : Prop :=
  antichain A ∧ ∀ x ∈ A, x%2=1 ∧ x%3≠0 ∧ ∃ t, x ∈ layer t ∧ k ≤ odds x t

def weight (A : Finset ℕ) : ℝ := ∑ x ∈ A, (1:ℝ)/x

def upper (C : ℝ) : Prop :=
  ∃ k : ℕ, ∀ A : Finset ℕ, far k A → weight A ≤ C * density

def approach (C : ℝ) : Prop :=
  ∀ k : ℕ, ∀ ε : ℝ, 0 < ε → ∃ A : Finset ℕ, far k A ∧ C - ε < weight A

theorem density_of_approach {C : ℝ} (p : 0<C) (h : upper C) (a : approach C) :
    density = 1 := by
  obtain ⟨k,b⟩ := h
  apply le_antisymm
  · exact le_of_tendsto natural (Eventually.of_forall fun n =>
      (ScaleCount.unit Converges n).2)
  by_contra! e
  have q : 0 < C - C*density := sub_pos.mpr (mul_lt_of_lt_one_right p e)
  obtain ⟨A,u,v⟩ := a k _ q
  linarith only [v,b A u]

theorem sufficient {C : ℝ} (p : 0<C) (h : upper C) (a : approach C) :
    ∀ x, 0<x → Converges x := by
  apply TreeBalance.criterion.mp
  simpa only [density_of_approach p h a,mul_one] using TreeBalance.exactRate

/-- No fixed-depth exact bound is required for this asymptotic form. -/
def asymptotic (C : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ k : ℕ,
    ∀ A : Finset ℕ, far k A → weight A ≤ C * density + ε

theorem asymptotic_sufficient {C : ℝ} (p : 0<C) (h : asymptotic C) (a : approach C) :
    ∀ x, 0<x → Converges x := by
  have u : density ≤ 1 := le_of_tendsto natural
    (Eventually.of_forall fun n => (ScaleCount.unit Converges n).2)
  have d : density = 1 := by
    apply le_antisymm u
    by_contra! e
    have q : 0 < (C - C*density)/3 :=
      div_pos (sub_pos.mpr (mul_lt_of_lt_one_right p e)) (by norm_num)
    obtain ⟨k,b⟩ := h _ q
    obtain ⟨A,f,v⟩ := a k _ q
    linarith only [q,v,b A f]
  apply TreeBalance.criterion.mp
  simpa only [d,mul_one] using TreeBalance.exactRate

#print axioms asymptotic_sufficient
#print axioms shortcut
#print axioms path
#print axioms odd_level
#print axioms density_of_approach
#print axioms sufficient
end
end TreeAntichain
