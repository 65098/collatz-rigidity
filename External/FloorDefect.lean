import FloorBits
import FloorRootDensity

/-! One defective shortcut edge is compatible with a nonvanishing bit sum. -/
namespace FloorDefect
open Finset FloorRoot CrossScale Clock24 FloorBits Q3ShellCount Classical
noncomputable section

def color (h : ℕ) := (box h).filter (Hits 5)

theorem powers (n t : ℕ) : ∃ m : ℕ, run (2^n) t=2^m := by
  induction t with
  | zero => exact ⟨n,rfl⟩
  | succ t ih =>
    obtain ⟨m,e⟩ := ih
    rw [run,e]
    cases m with
    | zero => exact ⟨1,by decide⟩
    | succ m => exact ⟨m,by simp [pow_succ',T]⟩

theorem avoid {a : ℕ} (o : a%2=1) (p : 1<a) (n : ℕ) : ¬Hits a (2^n) := by
  rintro ⟨t,e⟩
  obtain ⟨m,r⟩ := powers n t
  rw [e] at r
  cases m with
  | zero => simp only [pow_zero] at r;omega
  | succ m => rw [pow_succ'] at r;omega

theorem jump {a x : ℕ} (e : x≠a) : Hits a x ↔ Hits a (T x) := by
  constructor
  · rintro ⟨i,t⟩
    cases i with
    | zero => exact False.elim (e t)
    | succ i => exact ⟨i,by rw [Nat.add_comm,shifted] at t;exact t⟩
  rintro ⟨i,t⟩
  exact ⟨1+i,by rw [shifted];exact t⟩

theorem defect (x : ℕ) : (Hits 5 x ↔ Hits 5 (T x)) ↔ x ≠ 5 := by
  refine ⟨?_,jump⟩
  rintro h rfl
  exact avoid (by decide : 5%2=1) (by decide) 3 (h.mp ⟨0,rfl⟩)

theorem separate {x : ℕ} (p : Hits 5 x) : ¬Hits 85 x := by
  obtain ⟨i,t⟩ := p
  rintro ⟨j,u⟩
  rcases le_total i j with l|l
  · have b : Hits 85 5 := ⟨j-i,by rw [←t,←shifted,Nat.add_sub_of_le l,u]⟩
    exact avoid (by decide : 85%2=1) (by decide) 3 ((jump (by decide)).mp b)
  have b : Hits 5 85 := ⟨i-j,by rw [←u,←shifted,Nat.add_sub_of_le l,t]⟩
  exact avoid (by decide : 5%2=1) (by decide) 7 ((jump (by decide)).mp b)

theorem both :
    ∃ c d L : ℕ, ∀ h ≥ L, 2^h ≤ c*(color h).card ∧
      2^h ≤ d*(2^h-(color h).card) := by
  obtain ⟨c,K,g⟩ := FloorRootDensity.shell 5 (by decide) (by decide)
  obtain ⟨d,L,f⟩ := FloorRootDensity.shell 85 (by decide) (by decide)
  refine ⟨c,d,K+L,?_⟩
  intro h l
  have m := g (2^h) ((show K≤h by omega).trans Nat.lt_two_pow_self.le)
  have n := f (2^h) ((show L≤h by omega).trans Nat.lt_two_pow_self.le)
  change 2^h ≤ c*PrimitiveRoots.tally (fun i => Hits 5 (2^h+i)) (2^h) at m
  change 2^h ≤ d*PrimitiveRoots.tally (fun i => Hits 85 (2^h+i)) (2^h) at n
  rw [FloorZeroOne.tally_card (Hits 5)] at m
  rw [FloorZeroOne.tally_card (Hits 85)] at n
  have a : (box h).filter (Hits 85) ⊆ box h \ color h := by
    intro x hx
    obtain ⟨v,w⟩ := mem_filter.mp hx
    exact mem_sdiff.mpr ⟨v,fun b => separate (mem_filter.mp b).2 w⟩
  have b := card_le_card a
  rw [card_sdiff_of_subset (show color h ⊆ box h from filter_subset ..),FloorZeroOne.size] at b
  exact ⟨m,n.trans (Nat.mul_le_mul_left d b)⟩

theorem persistent :
    ∃ ε : ℝ, 0 < ε ∧ ∃ L : ℕ, ∀ h ≥ L, ε ≤ ∑ r ∈ range h, B (color h) h r := by
  obtain ⟨c,d,L,w⟩ := both
  refine ⟨1/(((c:ℝ)+1)*(d+1)),by positivity,L,?_⟩
  intro h l
  obtain ⟨u,v⟩ := w h l
  have g : color h ⊆ box h := filter_subset ..
  have k := (card_le_card g).trans (FloorZeroOne.size h).le
  have m : 2^h ≤ (c+1)*(color h).card := u.trans (Nat.mul_le_mul_right _ (Nat.le_succ c))
  have n : 2^h ≤ (d+1)*(2^h-(color h).card) := v.trans (Nat.mul_le_mul_right _ (Nat.le_succ d))
  have b : (2:ℝ)^h*2^h ≤ ((c:ℝ)+1)*(color h).card*((d+1)*((2^h-(color h).card:ℕ):ℝ)) :=
    by exact_mod_cast Nat.mul_le_mul m n
  rw [Nat.cast_sub k,Nat.cast_pow,Nat.cast_ofNat] at b
  rw [total g]
  field_simp
  linarith only [b]

#print axioms defect
#print axioms separate
#print axioms both
#print axioms persistent
end
end FloorDefect
