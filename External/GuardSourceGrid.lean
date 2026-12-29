-- Lean 4.30.0-rc2. Select after the grid. All descendants inherit the entire old clock grid.
import GuardSourceColors
import BranchLift
namespace GuardSourceGrid
open GuardSourceBloom GuardSourceTower IslandRestart IslandPortShear Classical LockGoal
noncomputable section

def rows (S : ℕ → Finset ℕ) (w : ℕ) : ℕ → ℕ → Finset ℕ
  | 0 => S
  | d+1 => nextRow (rows S w d) w

theorem sub (S : ℕ → Finset ℕ) (w d h : ℕ) : rows S w d h ⊆ S h := by
  induction d with
  | zero => exact Finset.Subset.refl _
  | succ d ih => exact (Finset.filter_subset _ _).trans ih

theorem retain {S : ℕ → Finset ℕ} (a : ∀ h, S h⊆core h) (b : ¬Summable (mass S))
    (w d : ℕ) : ¬Summable (mass (rows S w d)) := by
  induction d with
  | zero => exact b
  | succ d ih =>
    apply GuardSourceBloom.retain _ ih
    intro h x m
    have := (Finset.mem_filter.mp (Finset.mem_filter.mp (a h (sub S w d h m))).1).1
    rwa [pow_succ']

def Inherits (h x y : ℕ) := ∀ D i j, i≤h+1 → j≤h+1 →
    First D x i → First D (x+1) j →
    First D y i ∧ First D (y+1) j ∧ skew y D i j=skew x D i j

theorem inheritAll (h x t : ℕ) : Inherits h x (x+2^(h+1)*t) := by
  intro D i j l r a b
  obtain ⟨p,q⟩ := BranchLift.lift x t l a
  have e := BranchLift.lift (x+1) t r b
  rw [add_right_comm x 1] at e
  exact ⟨p,e.1,by unfold skew;rw [e.2,q]⟩

theorem branch {S : ℕ → Finset ℕ} (a : ∀ h, S h⊆core h) {w d h x : ℕ}
    (u : x∈rows S w (d+1) h) :
    ∃ y : ℕ → ℕ, ∀ r<2^w, ∃ j, h+w<j ∧ y r∈rows S w d j ∧
      y r%2^(h+1+w)=x+2^(h+1)*r ∧ Inherits h x (y r) ∧ OrbitWindows.Boundary (y r) := by
  have f (r : ℕ) (l : r<2^w) :
      ∃ y j, h+w<j ∧ y∈rows S w d j ∧ y%2^(h+1+w)=x+2^(h+1)*r ∧
        Inherits h x y ∧ OrbitWindows.Boundary y := by
    obtain ⟨j,p,y,v,e⟩ := (Finset.mem_filter.mp u).2 r l
    have g := (Finset.mem_filter.mp (Finset.mem_filter.mp (a j (sub _ _ _ _ v))).1).2
    refine ⟨y,j,p,v,e,?_,g.1.1.2⟩
    have z : x+2^(h+1)*(r+2^w*(y/2^(h+1+w)))=y := by
      rw [mul_add,← add_assoc,← mul_assoc,← pow_add,← e,Nat.mod_add_div]
    exact z ▸ inheritAll h x (r+2^w*(y/2^(h+1+w)))
  choose! y g using f
  exact ⟨y,g⟩

-- Local labels cannot force more fresh bits than their own information content.
theorem price {α : Type*} {w B : ℕ} (Y : Finset α) (f : ℕ → α) (F : ℕ → Finset ℕ)
    (tags : ∀ r<2^w, f r∈Y)
    (bits : ∀ r<2^w, F r⊆Finset.range w ∧ B≤(F r).card)
    (lock : ∀ r<2^w, ∀ i∈F r, ∀ s<2^w, f r=f s → r%2^i=s%2^i → r%2^(i+1)=s%2^(i+1)) :
    2^B≤Y.card := by
  let A := Finset.range (2^w)
  have lab : ∀ r∈A, f r∈Y := fun _ v => tags _ (Finset.mem_range.mp v)
  have l : 2^w*2^B ≤ ∑ r∈A, 2^(F r).card := by
    apply le_trans _ (Finset.sum_le_sum (s:=A) (f:=fun _ => 2^B)
      (fun r v => Nat.pow_le_pow_right (by decide : 0<2) (bits r (Finset.mem_range.mp v)).2))
    simp [A]
  rw [← Finset.sum_fiberwise_of_maps_to (g:=f) (t:=Y) lab] at l
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos w)
  apply l.trans
  rw [mul_comm,← smul_eq_mul,← Finset.sum_const]
  apply Finset.sum_le_sum
  intro y _
  apply PathBudget.bound (F:=F) (Finset.filter_subset _ _)
  · exact fun r v => (bits r (Finset.mem_range.mp (Finset.mem_filter.mp v).1)).1
  intro r v i b s g
  obtain ⟨p,q⟩ := Finset.mem_filter.mp v
  obtain ⟨t,m⟩ := Finset.mem_filter.mp g
  exact lock r (Finset.mem_range.mp p) i b s (Finset.mem_range.mp t) (q.trans m.symm)
#print axioms retain
#print axioms branch
#print axioms price
end
end GuardSourceGrid
