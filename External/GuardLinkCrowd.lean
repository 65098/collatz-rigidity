-- Lean 4.30.0-rc2. Gain in distinct middle values or many repeated complete high/middle records.
import GuardLinkFan
namespace GuardLinkCrowd
open GuardLinkFan GuardDualTable StripRectThrough Finset Classical
noncomputable section
variable {n : ℕ} {F : Data n} {j r k : Fin (n+1)} {L R : Finset ℕ} {z : ℕ}
def mids (R : Finset ℕ) (D : ℕ → Port n) := R.biUnion fun v => rest (D v)
def fiber (R : Finset ℕ) (D : ℕ → Port n) (y : ℕ) :=
  R.filter fun v => y∈rest (D v)
def rich (R : Finset ℕ) (D : ℕ → Port n) (q : ℕ) :=
  (mids R D).filter fun y => q<(fiber R D y).card
theorem mass {D : ℕ → Port n} (h : ∀ v∈R, Chosen F j r k L R z v (D v)) (q : ℕ) :
    R.card*(N n-1) ≤ q*(mids R D).card+R.card*(rich R D q).card := by
  have e : ∑ v∈R,(rest (D v)).card=∑ y∈mids R D,(fiber R D y).card := by
    have b (v) (t : v∈R) : rest (D v)=(mids R D).filter fun y => y∈rest (D v) := by
      ext y
      exact ⟨fun w => mem_filter.mpr ⟨mem_biUnion.mpr ⟨v,t,w⟩,w⟩,fun w => (mem_filter.mp w).2⟩
    simp_rw [fiber,card_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro v t
    exact (congrArg card (b v t)).trans (card_filter ..)
  have l : R.card*(N n-1)≤∑ v∈R,(rest (D v)).card := by
    rw [← smul_eq_mul,← sum_const];exact sum_le_sum (fun v u => GuardLinkFan.size (h v u))
  rw [e] at l
  apply l.trans
  have b : ∑ y∈mids R D,(fiber R D y).card ≤
      ∑ y∈mids R D,(q+if q<(fiber R D y).card then R.card else 0) := by
    apply sum_le_sum
    intro y _
    have a : (fiber R D y).card≤R.card := card_filter_le ..
    split <;> omega
  apply b.trans
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul,mul_comm q,mul_comm R.card]
  exact le_rfl
theorem common (a : 5000≤n) (l : F.h r<F.h j) (d : Ok F)
    {D : ℕ → Port n} (h : ∀ v∈R, Chosen F j r k L R z v (D v))
    {y q} (m : y∈rich R D q) :
    y≠F.z r ∧ ∃ V⊆R,q<V.card ∧ ∃ P : ℕ × ℕ × ℕ × ℕ,
      ∀ v∈V, ∃ i∈(D v).S, i≠(D v).i ∧ mid (D v) i=y ∧ pattern (D v) i=P := by
  obtain ⟨u,t⟩ := mem_filter.mp m
  obtain ⟨w,b,g⟩ := mem_biUnion.mp u
  obtain ⟨o,p,e⟩ := mem_image.mp g
  have c := (mem_erase.mp p).2
  refine ⟨fun r => outside a d (h w b) (r ▸ g),fiber R D y,filter_subset ..,t,
    pattern (D w) o,?_⟩
  intro v f
  obtain ⟨x,s⟩ := mem_filter.mp f
  obtain ⟨i,r,j0⟩ := mem_image.mp s
  obtain ⟨ne,Y⟩ := mem_erase.mp r
  exact ⟨i,Y,ne,j0,propagate a l (h v x) (h w b) Y c (j0.trans e.symm)⟩
theorem gain (a : 5000≤n) (l : F.h r<F.h j) (d : Ok F)
    (w : Box F j r k L R) (u : z∈L) :
    ∃ D : ℕ → Port n, (∀ v∈R, Chosen F j r k L R z v (D v)) ∧ ∀ q,
      R.card*(N n-1) ≤ q*(mids R D).card+R.card*(rich R D q).card ∧
      ∀ y∈rich R D q, y≠F.z r ∧ ∃ V⊆R,q<V.card ∧ ∃ P : ℕ × ℕ × ℕ × ℕ,
        ∀ v∈V, ∃ i∈(D v).S, i≠(D v).i ∧ mid (D v) i=y ∧ pattern (D v) i=P := by
  obtain ⟨D,h⟩ := GuardLinkFan.select w u
  exact ⟨D,h,fun q => ⟨mass h q,fun _ m => common a l d h m⟩⟩
#print axioms gain
end
end GuardLinkCrowd
