-- Lean 4.30.0-rc2. External/DepthTransition. Arbitrary finite-resolution covers.
import IslandPortResolution
import DepthTransition
namespace IslandPortMetric
open IslandRestart IslandPortShear SafeSources LocalDiversity DepthTransition Classical
noncomputable section

def Menu (h L : ℕ) (S : Finset ℕ) (Y : Finset ℝ) :=
  ∀ y∈S, ∀ j k, First (h/8) y j → First (h/8) (y+1) k →
    ∃ z∈Y, z≤skew y (h/8) j k ∧ skew y (h/8) j k<z+1/2^L

theorem mass {h x m L : ℕ} (l : 2^128≤h) (b : m≤h/2)
    (d : L≤StripSigned.K (h/8)+1) {S : Finset ℕ} (sub : S ⊆ node h x m)
    {Y : Finset ℝ} (v : Menu h L S Y) :
    S.card*2^(m+L) ≤ Y.card*(h+2)*2^(h+1) := by
  have w (y : ℕ) : ∃ i j : ℕ, ∃ z : ℝ, y∈S →
      First (h/8) y i ∧ First (h/8) (y+1) j ∧ max i j≤h+1 ∧
      L≤max i j-min i j ∧ m≤min i j ∧ z∈Y ∧
      z≤skew y (h/8) i j ∧ skew y (h/8) i j<z+1/2^L := by
    unfold StripSigned.K at d
    by_cases t : y∈S
    · obtain ⟨r,p⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp (sub t)).1
      have e : ¬StripLockGap.exception (ActiveWalk.window 5 1) h y :=
        fun a => a.elim p.1 p.2
      have g := (Finset.mem_filter.mp r).2
      obtain ⟨i,j,a,B,c,_,f⟩ := StripLockGap.bound l g e
      obtain ⟨z,u,q⟩ := v y t i j a B
      have A := HalfGap.late l (fun t => g.1.2 (.inl t)) a
      have C := HalfGap.late l (fun t => g.1.2 (.inr t)) B
      exact ⟨i,j,z,fun _ => ⟨a,B,by omega,by omega,by omega,u,q⟩⟩
    exact ⟨0,0,0,fun a => (t a).elim⟩
  choose I J Z f using w
  have s : S ⊆ Finset.range (2^(h+1)) := by
    rw [pow_succ']
    intro y t
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (sub t)).1).1).1
  apply IslandPortResolution.cover (D:=h/8) (I:=I) (J:=J) s
    (fun y t => by obtain ⟨a,B,c,e,g,_⟩ := f y t;exact ⟨a,B,c,e,g⟩) (x%2^m)
    (fun _ t => (Finset.mem_filter.mp (sub t)).2) Y Z (fun y t => (f y t).2.2.2.2.2.1)
  intro y t u a eq _
  obtain ⟨_,_,_,_,_,_,r,R⟩ := f y t
  obtain ⟨_,_,_,_,_,_,k,K⟩ := f u a
  rw [abs_lt];constructor <;> linarith

theorem many {h x L : ℕ} (l : 2^128≤h) (t : Transition h x)
    (d : L≤StripSigned.K (h/8)+1) {Y : Finset ℝ} (v : Menu h L (node h x (h/2)) Y) :
    2^L < 4*(h+1)^2*(h+2)*Y.card := by
  have e := mass (x:=x) l (le_refl (h/2)) d (Finset.Subset.refl _) v
  have z := t.2.2
  apply Nat.lt_of_mul_lt_mul_right (a:=2^h)
  calc
    _ = 2^h * 2^L := by ring
    _ < (h+1)^2*(2*2^(h/2)*(node h x (h/2)).card)*2^L :=
      Nat.mul_lt_mul_of_pos_right z (by positivity)
    _ = 2*(h+1)^2*((node h x (h/2)).card*2^(h/2+L)) := by rw [pow_add 2 (h/2)];ring
    _ ≤ 2*(h+1)^2*(Y.card*(h+2)*2^(h+1)) := Nat.mul_le_mul_left _ e
    _ = _ := by rw [pow_succ 2 h];ring
#print axioms mass
#print axioms many
end
end IslandPortMetric
