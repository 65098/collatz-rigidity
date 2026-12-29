import FuseWarm
namespace FuseShift
open Finset Classical FuseState FuseWarm FuseFamily FuseUniform FuseTime GateTest
noncomputable section

variable {T H R h c x N : ℕ}

def event (h c y : ℕ) := ¬(Converges y ↔ Converges (3^h*y+c))
def events (h c x N : ℕ) := (range N).filter fun j => event h c (x+j)

theorem single (u : Ready T) (p : 0 < H) (i : h ≤ R) (l : c ≤ 2^(R*R)) :
    (H:ℝ)*(events h c x N).card ≤ ((N:ℝ)+2^(clock H R))*price T R := by
  let t := clock H R
  let F : Tags := {(h,c)}
  have a : events h c x N ⊆ failures F t x N := by
    intro j b
    obtain ⟨j1,j2⟩ := mem_filter.mp b
    exact mem_filter.mpr ⟨j1,fun g => j2 (labels g (h,c) (mem_singleton_self _))⟩
  have d : ((events h c x N).card:ℝ) ≤ ((N:ℝ)+2^t)*FuseLimit.miss t (h,c) := by
    apply (Nat.cast_le.mpr (card_le_card a)).trans
    simpa [rate,F] using FuseUniform.finite F t x N
  apply (mul_le_mul_of_nonneg_left d (Nat.cast_nonneg H)).trans
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (wide u p i l) (by positivity)

theorem boundary (u : Ready T) (p : 0 < H) :
    (H:ℝ)*(changes x N).card ≤ ((N:ℝ)+2^(H*H))*price T 0 := by
  have e : changes x N = events 0 1 x N := by simp [changes,events,event]
  rw [e]
  simpa [clock] using single (x:=x) (N:=N) (c:=1) u p (le_refl 0) (by decide)

theorem positive (T R : ℕ) : 0 < price T R := by unfold price K;positivity

theorem uniform (u : Ready T) (p : 0 < H) (i : h ≤ R) (l : c ≤ 2^(R*R))
    (a : 2^(clock H R) ≤ N) :
    (H:ℝ)*(events h c x N).card ≤ 2*N*price T R := by
  apply (single u p i l).trans
  apply mul_le_mul_of_nonneg_right _ (positive T R).le
  have b : (2:ℝ)^(clock H R) ≤ N := by exact_mod_cast a
  linarith

def amount (A : Tags) (y : ℕ) := (A.filter fun i => event i.1 i.2 y).card

def inBox (A : Tags) (R : ℕ) := ∀ i ∈ A, i.1 ≤ R ∧ i.2 ≤ 2^(R*R)

theorem exchange (A : Tags) (x N : ℕ) :
    ∑ j ∈ range N, (amount A (x+j):ℝ) = ∑ i ∈ A, ((events i.1 i.2 x N).card:ℝ) := by
  have eq {α : Type} (S : Finset α) (f : α → Prop) [DecidablePred f] :
      ((S.filter f).card:ℝ) = ∑ a ∈ S, if f a then (1:ℝ) else 0 := by simp
  unfold amount events
  simp_rw [eq]
  rw [sum_comm]

theorem average (u : Ready T) (p : 0 < H) {A : Tags} (f : inBox A R)
    (a : 2^(clock H R) ≤ N) :
    (H:ℝ)*(∑ j ∈ range N, (amount A (x+j):ℝ)) ≤ A.card*(2*N*price T R) := by
  rw [exchange,←nsmul_eq_mul A.card,←sum_const,mul_sum]
  exact sum_le_sum fun i I => uniform u p (f i I).1 (f i I).2 a
#print axioms average
end
end FuseShift
