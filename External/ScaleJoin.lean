import ScaleSparse
namespace ScaleJoin
open Finset Classical CrossScale ScaleAtom NetGraph
noncomputable section
variable {M x y N : ℕ} {A : Finset ℕ}

def climb (A : Finset ℕ) := A.filter fun y => y%2=1
def joins (A : Finset ℕ) := A.filter fun y => y%6=2
def exits (N : ℕ) (A : Finset ℕ) := A.filter fun y => N ≤ T y
def reaches (A : Finset ℕ) (x y : ℕ) :=
  ∃ t, run y t=x ∧ ∀ i < t, run y i ∈ A

theorem columns (u : legal (2*M) A) : (ScaleAtom.top M A).card = (climb A).card := by
  let S := A.filter fun x => x<M
  let V := A.filter fun x => x%2=0
  have e : V = S.image (fun x => 2*x) := by
    ext x
    simp only [V,S,mem_filter,mem_image]
    constructor
    · rintro ⟨p,q⟩
      have l := mem_range.mp (u.1 p)
      have g : T x=x/2 := by simp [T,q]
      have y := (u.2.2.2 x l (by rw [g];omega)).mpr p
      rw [g] at y
      exact ⟨x/2,⟨y,by omega⟩,by omega⟩
    rintro ⟨y,⟨p,q⟩,rfl⟩
    have g : T (2*y)=y := by simp [T]
    exact ⟨(u.2.2.2 _ (by omega) (by rw [g];omega)).mp (by rw [g];exact p),by omega⟩
  have a : V.card = S.card := by rw [e,card_image_of_injective _ (by intro i j w;dsimp at w;omega)]
  have b : S.card + (ScaleAtom.top M A).card = A.card := by
    have f : ScaleAtom.top M A = A.filter (fun x => ¬x<M) := by
      ext x
      simp only [ScaleAtom.top,mem_inter,mem_Ico,mem_filter]
      by_cases p : x ∈ A
      · have := mem_range.mp (u.1 p)
        simp [p];omega
      simp [p]
    rw [f]
    exact card_filter_add_card_filter_not ..
  have c : V.card + (climb A).card = A.card := by
    have f : climb A = A.filter (fun x => ¬x%2=0) := by
      ext x;rw [climb,mem_filter,mem_filter];exact and_congr_right fun _ => by omega
    rw [f]
    exact card_filter_add_card_filter_not ..
  omega

theorem route (p : x ∈ A) (q : T x ∉ A) (u : atom N A) : ∀ y ∈ A, reaches A x y := by
  apply ScaleAtom.full u p (show reaches A x x from ⟨0,rfl,by simp⟩)
  intro y a b
  constructor
  · rintro ⟨t,e,h⟩
    refine ⟨1+t,by rw [Clock24.shifted];exact e,?_⟩
    intro i l
    cases i with
    | zero => exact a
    | succ i => rw [Nat.add_comm i 1,Clock24.shifted];exact h i (by omega)
  rintro ⟨t,e,h⟩
  cases t with
  | zero =>
    change y=x at e
    exact False.elim (q (e ▸ b))
  | succ t =>
    rw [Nat.add_comm t 1,Clock24.shifted] at e
    refine ⟨t,e,fun i l => ?_⟩
    have g := h (1+i) (by omega)
    rw [Clock24.shifted] at g
    exact g

theorem one (u : atom N A) : (exits N A).card ≤ 1 := by
  have v (z) (a : z ∈ exits N A) : T z ∉ A :=
    fun b => (mem_filter.mp a).2.not_gt (mem_range.mp (u.1.1 b))
  apply card_le_one.mpr
  intro x a y b
  obtain ⟨t,e,h⟩ := route (mem_filter.mp a).1 (v x a) u y (mem_filter.mp b).1
  by_cases l : 1<t
  · exact False.elim (v y b (h 1 l))
  by_cases p : t=1
  · subst t
    exact False.elim (v y b (by rw [show T y=x from e];exact (mem_filter.mp a).1))
  rw [show t=0 by omega] at e
  exact e.symm

theorem joinOdd (u : legal N A) : (joins A).card ≤ (climb A).card := by
  apply card_le_card_of_injOn (fun y => (2*y-1)/3)
  · intro y a
    obtain ⟨p,q⟩ := mem_filter.mp a
    have l := mem_range.mp (u.1 p)
    have e : T ((2*y-1)/3)=y := by unfold T;split <;> omega
    exact mem_filter.mpr ⟨(u.2.2.2 ((2*y-1)/3) (by omega) (by rw [e];omega)).mp (by rw [e];exact p),by dsimp;omega⟩
  intro i a j b e
  have := (mem_filter.mp a).2
  have := (mem_filter.mp b).2
  dsimp at e;omega
#print axioms columns
end
end ScaleJoin
