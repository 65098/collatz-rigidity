import PaperSizeReal
import PaperScale
import TreeSidonEnergy

namespace IntentAudit
open Q1Retention

theorem real_cubic {j y : ℕ} {X : ℝ} (p : 1 ≤ X)
    (hj : 4096 ≤ j) (hy : 2^(j-1) ≤ y) (hx : X^4 ≤ (2:ℝ)^(5*j))
    {U : Finset ℕ} (hu : U ⊆ tree y 0 ((j-1)/4+2) X) :
    PaperEnergy.energy3 U ≤ 6*14^3*U.card^3 := by
  have l := Nat.floor_le (show 0 ≤ X by linarith)
  have m : (↑⌊X⌋₊:ℝ)^4 ≤ (2:ℝ)^(5*j) :=
    (pow_le_pow_left₀ (by positivity) l 4).trans hx
  apply PaperScale.energy (X:=⌊X⌋₊) hj hy (by exact_mod_cast m)
  intro x h
  obtain ⟨o,v,b,r,_,e,t⟩ := (member p).mp (hu h)
  exact ⟨o,v,b,r,e,t⟩

theorem real_band {y b d : ℕ} {X : ℝ} (px : 1 ≤ X) (bd : b ≤ d)
    (l : 6*(3:ℝ)^(3*(d-b))*(3/2:ℝ)^d<y)
    (s : 4*((3/2:ℝ)^d)^2*(2*X*3^(d-b)/(y:ℝ))<y)
    (q : ((3/2:ℝ)^d)^3*(2*X*3^(d-b)/(y:ℝ))^2<y) :
    PaperTriple.B3 (· ∈ tree y b d X) := by
  have e : b + (d-b) = d := by omega
  have f := Nat.floor_le (show 0 ≤ X by linarith)
  have g : 2*(↑⌊X⌋₊:ℝ)*3^(d-b)/(y:ℝ) ≤ 2*X*3^(d-b)/(y:ℝ) := by gcongr
  have u (x : ℕ) (a : x ∈ tree y b d X) :
      PaperTriple.source y b (d-b) ⌊X⌋₊ x := by
    unfold PaperTriple.source
    rw [e]
    exact (member px).mp a
  intro a b' c d' e' f' h i j k m n
  apply PaperTriple.bound (m:=b) (w:=d-b) (X:=⌊X⌋₊) (y:=y) _ _ _
    (u _ h) (u _ i) (u _ j) (u _ k) (u _ m) (u _ n)
  · rwa [e]
  · rw [e]; apply lt_of_le_of_lt _ s; gcongr
  · rw [e]; apply lt_of_le_of_lt _ q; gcongr

theorem real_weighted {V : Finset ℕ} {w : ℕ → ℝ} {X η : ℝ}
    (p : ∀ a ∈ V, 0 < a) (pos : ∀ a ∈ V, 0 ≤ w a) (u : 0 ≤ η)
    (s : TreeSidon.Sidon (fun a => a ∈ V ∧ 1 ≤ a ∧ (a:ℝ) ≤ X))
    (t : ∀ a ∈ V, X < (a:ℝ) → w a ≤ η) :
    TreeSidonEnergy.energy V w ≤ 4*η*(∑ a ∈ V, w a)^3 := by
  apply TreeSidonEnergy.bound (X:=⌊X⌋₊) p pos u
  · intro a ha b hb c hc d hd i j k l e
    have low (z : ℕ) (h : z ∈ V) (r : z ≤ ⌊X⌋₊) :
        z ∈ V ∧ 1 ≤ z ∧ (z:ℝ) ≤ X := by
      have m := p z h
      have nn : 0 ≤ X := by
        by_contra! neg
        rw [Nat.floor_of_nonpos neg.le] at r
        omega
      exact ⟨h,m,(Nat.le_floor_iff nn).mp r⟩
    exact s (low _ ha i) (low _ hb j) (low _ hc k) (low _ hd l) e
  · intro a h l
    exact t a h (lt_of_not_ge fun v => l.not_ge (Nat.le_floor v))

#print axioms real_cubic
#print axioms real_band
#print axioms real_weighted
end IntentAudit
