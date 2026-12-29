import FloorDefect
import Proofs.WordClock

/-! Exactly one changed color in the entire preterminal shortcut window. -/
namespace FloorDefectTop
open FloorDefect Finset FloorRoot CrossScale Clock24 FloorBits Q3ShellCount Classical
open Competition.WordClock
noncomputable section
variable {h x i r : ℕ}

def shiftedColor (h r : ℕ) := (box h).filter fun x => Hits 5 (run x r)

theorem dichotomy (x i : ℕ) : x = 2^i*run x i ∨ 3*x ≤ 2^i*run x i := by
  induction i with
  | zero => simp [run]
  | succ i ih =>
    rw [run,pow_succ,mul_assoc]
    have v : run x i ≤ 2*T (run x i) := by unfold T;split <;> omega
    rcases ih with e|e
    · by_cases p : run x i%2=0
      · left
        exact e.trans (by rw [show 2*T (run x i)=run x i by rw [T,if_pos p];omega])
      right
      have g : 3*run x i ≤ 2*T (run x i) := by rw [T,if_neg p];omega
      exact (show 3*x=2^i*(3*run x i) by rw [mul_left_comm,←e]).trans_le
        (Nat.mul_le_mul_left _ g)
    exact .inr (e.trans (Nat.mul_le_mul_left _ v))

theorem early (p : 2≤h) (a : x ∈ box h) (m : i<r) (l : r<h) (e : run x i=5) :
    r=h-1 ∧ x=5*2^(h-2) := by
  have u := (mem_Ico.mp a).1
  have v := Nat.pow_le_pow_right (by decide : 0<2) (by omega : i≤h-2)
  have w : 2^h = 2^(h-2)*4 := by rw [←show 2^2=(4:ℕ) by decide,←pow_add,Nat.sub_add_cancel p]
  have := Nat.two_pow_pos i
  have q := dichotomy x i
  rw [e] at q
  have t : i=h-2 := by
    by_contra n
    have g := Nat.pow_le_pow_right (by decide : 0<2) (by omega : i+1≤h-2)
    rw [pow_succ] at g
    omega
  rw [t] at q
  omega

theorem pair (p : 2≤h) :
    run (5*2^(h-2)) (h-1) = 8 ∧ Hits 5 (5*2^(h-2)) ∧
    run (7*2^(h-2)) (h-1) = 11 ∧ Hits 5 (7*2^(h-2)) ∧ Hits 5 11 := by
  have a : Hits 5 11 := ⟨6,by decide⟩
  rw [mul_comm 5,mul_comm 7,show h-1=h-2+1 by omega,shifted,shifted,
    (evenBlock _ 5 1 0).2.1,(evenBlock _ 7 1 0).2.1]
  refine ⟨by decide,⟨_,(evenBlock _ 5 1 0).2.1⟩,by decide,?_,a⟩
  exact ⟨h-2+7,by rw [shifted,(evenBlock _ 7 1 0).2.1];decide⟩

theorem unique (p : 2≤h) (a : x ∈ box h) (l : r<h) :
    ¬(Hits 5 x ↔ Hits 5 (run x r)) ↔ r=h-1 ∧ x=5*2^(h-2) := by
  constructor
  · intro f
    by_contra n
    apply f
    constructor
    · rintro ⟨i,e⟩
      have z : r≤ i := le_of_not_gt (fun m => n (early p a m l e))
      exact ⟨i-r,by rw [←shifted,Nat.add_sub_of_le z,e]⟩
    rintro ⟨i,e⟩
    exact ⟨r+i,by rwa [shifted]⟩
  rintro ⟨rfl,rfl⟩ e
  have g := e.mp (pair p).2.1
  rw [(pair p).1] at g
  exact avoid (by decide : 5%2=1) (by decide) 3 g

theorem leaf (P : ℕ → Prop) (a : i<2^h) :
    avg ((box h).filter P) h h i = if P (2^h+i) then 1 else 0 := by
  have e : col ((box h).filter P) h i = ({2^h+i} : Finset ℕ).filter P := by
    ext y
    simp only [col,mem_filter,mem_singleton,box,mem_Ico,pow_succ]
    constructor
    · rintro ⟨⟨⟨s,t⟩,v⟩,z⟩
      have j := Nat.add_mod_right (y-2^h) (2^h)
      rw [Nat.sub_add_cancel s,z,Nat.mod_eq_of_lt (by omega : y-2^h<2^h)] at j
      exact ⟨by omega,v⟩
    rintro ⟨rfl,v⟩
    exact ⟨⟨by omega,v⟩,by rw [Nat.add_comm,Nat.add_mod_right,Nat.mod_eq_of_lt a]⟩
  rw [avg,e]
  by_cases p : P (2^h+i) <;> simp [p]
  exact card_eq_one.mpr ⟨_,filter_true_of_mem (fun x hx => (mem_singleton.mp hx).symm ▸ p)⟩

theorem stable (p : 2≤h) (l : r<h-1) : shiftedColor h r=color h := by
  ext x
  simp only [shiftedColor,color,mem_filter]
  by_cases a : x ∈ box h
  · have e : Hits 5 x ↔ Hits 5 (run x r) := by
      by_contra f
      have := (unique p a (by omega : r<h)).mp f
      omega
    simp [a,e]
  simp [a]

theorem correction (p : 2≤h) :
    B (shiftedColor h (h-1)) h (h-1) =
      B (color h) h (h-1)+1/(2:ℝ)^(h+1) := by
  have a : (2:ℕ)^h = 2^(h-2)*4 := by rw [←show (2:ℕ)^2=4 by decide,←pow_add,Nat.sub_add_cancel p]
  have b : (2:ℕ)^(h-1)=2^(h-2)*2 := by rw [←pow_succ,show h-2+1=h-1 by omega]
  have v := Nat.two_pow_pos (h-2)
  have u : (2:ℕ)^(h-2)<2^(h-1) := by omega
  rw [←sub_eq_iff_eq_add',B,B,←sub_div,←sum_sub_distrib,show h-1+1=h by omega,
    sum_eq_single_of_mem _ (mem_range.mpr u)]
  · obtain ⟨g,o,t,w,e⟩ := pair p
    have l : (2:ℕ)^(h-2)<2^h := by omega
    have m : (2:ℕ)^(h-2)+2^(h-1)<2^h := by omega
    unfold shiftedColor color
    rw [leaf _ l,leaf _ m,leaf _ l,leaf _ m,
      show (2:ℕ)^h+2^(h-2)=5*2^(h-2) by omega,
      show (2:ℕ)^h+(2^(h-2)+2^(h-1))=7*2^(h-2) by omega]
    have r : ¬Hits 5 8 := avoid (by decide : 5%2=1) (by decide) 3
    simp only [g,t,r,o,w,e,if_false,if_true]
    rw [show h+1=h-1+2 by omega,pow_add]
    ring
  intro i hi d
  have l := mem_range.mp hi
  have e (j) (s : j<2^h) (z : 2^h+j≠5*2^(h-2)) :
      avg (shiftedColor h (h-1)) h h j=avg (color h) h h j := by
    have c : 2^h+j ∈ box h := mem_Ico.mpr ⟨by omega,by rw [pow_succ];omega⟩
    have eq : Hits 5 (2^h+j) ↔ Hits 5 (run (2^h+j) (h-1)) := by
      by_contra f
      exact z ((unique p c (by omega : h-1<h)).mp f).2
    unfold shiftedColor color
    rw [leaf _ s,leaf _ s]
    simp [eq]
  rw [e i (by omega) (by omega),e (i+2^(h-1)) (by omega) (by omega),sub_self]


theorem total (p : 2≤h) :
    (∑ r ∈ range h, B (shiftedColor h r) h r) =
      (∑ r ∈ range h, B (color h) h r) + 1/(2:ℝ)^(h+1) := by
  rw [←sub_eq_iff_eq_add',←sum_sub_distrib,sum_eq_single_of_mem (h-1) (mem_range.mpr (by omega))]
  · rw [correction p]; ring
  intro r hr e
  have := mem_range.mp hr
  rw [stable p (by omega : r<h-1),sub_self]

#print axioms unique
#print axioms pair
#print axioms stable
#print axioms correction
#print axioms total
end
end FloorDefectTop
