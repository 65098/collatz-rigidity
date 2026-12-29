-- Lean 4.30.0-rc2. Two schedules for reducing repeated endpoints.
import GuardClockReuse
namespace GuardClockShift
open GuardClockReuse IslandLadderLog IslandPortTower
def shared (n m y z u v : ℕ) := Bin n y ∧ Bin n z ∧ Bin m u ∧ Bin m v ∧
  (y=u ∨ y=v ∨ z=u ∨ z=v)
theorem close {n m y z u v : ℕ} (e : shared n m y z u v) : n<m+3 ∧ m<n+3 := by
  obtain ⟨a,b,c,d,r⟩ := e
  rcases r with rfl|rfl|rfl|rfl
  · exact ⟨separate c a,separate a c⟩
  · exact ⟨separate d a,separate a d⟩
  · exact ⟨separate c b,separate b c⟩
  exact ⟨separate d b,separate b d⟩

theorem half {h : ℕ} (p : Ready h) (a : 14*step h≤h) : Fits h (h/2) :=
  ⟨p,by omega,by omega⟩

def touch (h n y : ℕ) := ∃ z, Edge h n y z ∨ Edge h n z y

theorem binOf {h n y : ℕ} (p : Fits h n) (t : touch h n y) : Bin n y := by
  obtain ⟨z,e|e⟩ := t
  · exact (location p e).1
  exact (location p e).2

theorem six (y : ℕ) (S : Finset ℕ)
    (p : ∀ h∈S, Fits h (h/2) ∧ touch h (h/2) y) : S.card≤6 := by
  by_cases s : S.Nonempty
  · let a := S.min' s
    have va := p a (Finset.min'_mem S s)
    have b : S ⊆ Finset.Ico a (a+6) := by
      intro i e
      obtain ⟨u,v⟩ := p i e
      have := separate (binOf va.1 va.2) (binOf u v)
      exact Finset.mem_Ico.mpr ⟨Finset.min'_le S i e,by omega⟩
    exact (Finset.card_le_card b).trans (by simp)
  simp [Finset.not_nonempty_iff_eq_empty.mp s]

def agile (h : ℕ) := 7*step h+3*(h%step h)
theorem polynomial {h : ℕ} (p : Ready h) (a : 11*step h≤h) :
    Fits h (agile h) ∧ agile h≤10*step h := by
  have := Nat.mod_lt h (show 0<step h from Nat.mul_pos (by decide : 0<32768) (Nat.succ_pos _))
  unfold agile
  exact ⟨⟨p,by omega,by omega⟩,by omega⟩

theorem spaced {h j y : ℕ} (p : Fits h (agile h)) (q : Fits j (agile j))
    (a : touch h (agile h) y) (b : touch j (agile j) y)
    (e : h.log2=j.log2) (l : h<j) : h+step h≤j := by
  have g := binOf p a
  have f := binOf q b
  have u := separate g f
  have v := separate f g
  have r : step j=step h := by unfold step;rw [e]
  unfold agile at u v
  rw [r] at u v
  have m : h%step h=j%step h := by omega
  have s := Nat.mod_add_div h (step h)
  have t := Nat.mod_add_div j (step h)
  have z : h/step h<j/step h := by
    by_contra! w
    have := Nat.mul_le_mul_left (step h) w
    omega
  have := Nat.mul_le_mul_left (step h) z
  rw [Nat.mul_succ] at this
  omega
#print axioms six
#print axioms spaced
end GuardClockShift
