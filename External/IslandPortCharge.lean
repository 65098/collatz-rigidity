-- Lean 4.30.0-rc2. Charge either end of an edge against its common source.
import IslandPortWidth
import ActiveSurvival
namespace IslandPortCharge
open IslandRestart IslandLadder IslandPortWidth PrimitiveRoots FloorUnion CrossScale
open AdjacentSmall Classical SummitResidue WordCover

def Cell (h k d r side y t x : ℕ) :=
  Bad r (x%2^r) ∧ ¬Fail k h (x+side) ∧ First (d+k) (x+side) t ∧ run (x+side) t=y
noncomputable def budget (k d r : ℕ) := (6*k+2)*2^(d+k-r)*tally (Bad r) (2^r)

theorem cell {h k d r : ℕ} (a : d+7*k≤h) (p : 0<k) (b : 6*h≤2^k)
    (v : r≤d+k) (side y t N : ℕ) :
    tally (Cell h k d r side y t) N ≤ budget k d r := by
  let W := (6*k+2)*2^(d+k-r)*2^r
  have z : W=(6*k+2)*2^(d+k) := by
    unfold W;rw [mul_assoc,← pow_add,Nat.sub_add_cancel v]
  have size : (6*k+1)*2^(d+k)<W := by
    rw [z];exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos _)
  have wp : 0<W := by omega
  unfold budget
  rw [← repeatCount _ _ (Nat.two_pow_pos _) _,← Nat.one_mul (tally _ W)]
  apply sumCover _ _ (fun j x => Cell h k d r side y t x ∧ j=x%W)
  · intro x _ f
    have l : 2^r∣W := dvd_mul_left _ _
    exact ⟨_,Nat.mod_lt x wp,by rw [Nat.mod_mod_of_dvd _ l];exact f.1,f,rfl⟩
  intro j _ _
  apply cover _ (fun _ x => Cell h k d r side y t x ∧ j=x%W)
  · exact fun _ _ g => ⟨0,by decide,g⟩
  rintro i _ x _ u _ ⟨⟨_,g,w,e⟩,m⟩ ⟨⟨_,g',w',e'⟩,n⟩
  have l := IslandPortWidth.near a p g b w w' (e.trans e'.symm)
  have q := IslandPortWidth.near a p g' b w' w (e'.trans e.symm)
  have l1 := Nat.mod_add_div x W
  have l2 := Nat.mod_add_div u W
  rcases lt_trichotomy (x/W) (u/W) with f|f|f
  · have j1 := Nat.mul_le_mul_left W f;rw [Nat.mul_succ] at j1;omega
  · rw [f] at l1;omega
  have j1 := Nat.mul_le_mul_left W f;rw [Nat.mul_succ] at j1;omega

def End (h k d r side y x : ℕ) := ∃ t≤6*h, Cell h k d r side y t x

theorem endpoint {h k d r : ℕ} (a : d+7*k≤h) (p : 0<k) (b : 6*h≤2^k)
    (v : r≤d+k) (side y N : ℕ) :
    tally (End h k d r side y) N ≤ budget k d r*(6*h+1) := by
  have z : tally (fun _ => True) (6*h+1)≤6*h+1 := by
    apply cover _ (fun j i => i=j)
    · exact fun i u _ => ⟨i,u,rfl⟩
    intro j _ i _ l _ e f;omega
  apply le_trans _ (Nat.mul_le_mul_left (budget k d r) z)
  apply sumCover _ _ (Cell h k d r side y)
  · rintro x _ ⟨t,u,g⟩
    exact ⟨t,by omega,trivial,g⟩
  exact fun t _ _ => cell a p b v side y t N

theorem price : ∃ C : ℝ, 0≤C ∧ ∀ k d R : ℕ, 1≤R → R^2≤d+k →
    R*(budget k d (R^2):ℝ)≤C*(6*k+2:ℝ)*2^(d+k) := by
  obtain ⟨C,p,q⟩ := ActiveWalk.allBad
  refine ⟨C,p,fun k d R l u => ?_⟩
  have m := q R l
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)] at m
  unfold budget;push_cast
  calc
    _ = (R*(tally (Bad (R^2)) (2^(R^2)):ℝ))*((6*k+2:ℝ)*2^(d+k-R^2)) := by ring
    _ ≤ _ := by
      apply (mul_le_mul_of_nonneg_right m (by positivity : (0:ℝ)≤(6*k+2:ℝ)*2^(d+k-R^2))).trans
      rw [mul_mul_mul_comm,← pow_add,Nat.add_sub_of_le u]
#print axioms endpoint
#print axioms price
end IslandPortCharge
