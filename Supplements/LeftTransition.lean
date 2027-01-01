import DepthClocks
import DepthTransition
namespace LeftTransition
open DepthTransition SafeSources LocalDiversity BranchBundle Filter GateTest Classical
theorem perHeight {h : ℕ} (l : 2^128≤h) (d : 2^h < (h+1)^2*(pool h).card) :
    (pool h).card ≤ 2*((pool h).filter (Transition h)).card := by
  refine (PrefixMass.unrestricted (pool h) h).trans
    (Nat.mul_le_mul_left _ (Finset.card_le_card ?_))
  intro x u
  obtain ⟨p,r⟩ := Finset.mem_filter.mp u
  refine Finset.mem_filter.mpr ⟨p,?_⟩
  let m := h/2
  have f : (pool h).card ≤ 2*2^m*(node h x m).card := r m (by unfold m; omega)
  have z := d.trans_le (Nat.mul_le_mul_left _ f)
  refine ⟨?_,?_,z⟩
  · obtain ⟨I,J,g⟩ := BranchPath.path l (Finset.mem_filter.mp (Finset.mem_filter.mp p).1).2
    refine ⟨I,J,fun D w y _ => ?_⟩
    obtain ⟨a,b,e,q⟩ := g D w
    have A := BranchLift.down (D:=D) (x%2^m) (x/2^m) e (by rw [Nat.mod_add_div];exact a)
    have B := BranchLift.down (D:=D) (x%2^m+1) (x/2^m) q
      (by rw [add_right_comm _ 1,Nat.mod_add_div];exact b)
    exact ⟨⟨e,A,BranchLift.lift _ _ e A⟩,⟨q,B,BranchLift.lift _ _ q B⟩⟩
  intro Y v
  have e := HalfGap.localBound l (le_refl (h/2)) v
  apply Nat.lt_of_mul_lt_mul_right (a:=2^(h+1))
  calc
    _ = 2^h * 2^(StripSigned.K (h/8)+1) := by rw [pow_succ,pow_succ];ring
    _ < (h+1)^2*(2*2^m*(node h x m).card)*2^(StripSigned.K (h/8)+1) :=
      Nat.mul_lt_mul_of_pos_right z (by positivity)
    _ = 2*(h+1)^2*((node h x m).card*2^(m+StripSigned.K (h/8)+1)) := by
      rw [add_assoc m,pow_add 2 m];ring
    _ ≤ _ := by rw [mul_assoc (2*(h+1)^2)];exact Nat.mul_le_mul_left _ e


#print axioms perHeight
end LeftTransition
namespace LeftTransition
open DepthTransition SafeSources LocalDiversity Classical IslandRestart IslandPortShear

theorem exactLabels {h x : ℕ} (l : 2^128≤h) (p : Transition h x) :
    ∃ Y : Finset ℝ, (∀ z, z∈Y ↔ ∃ y∈node h x (h/2), ∃ i j, First (h/8) y i ∧
      First (h/8) (y+1) j ∧ z=skew y (h/8) i j) ∧
      2^(StripSigned.K (h/8)) < 2*(h+1)^2*Y.card := by
  let S := node h x (h/2)
  have w (y : ℕ) : ∃ i j : ℕ, y∈S → First (h/8) y i ∧ First (h/8) (y+1) j := by
    by_cases q : y∈S
    · have m := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp q).1).1).2
      obtain ⟨i,j,a,b⟩ := DepthClocks.exists_pair l m (d:=h/8) (Finset.mem_Icc.mpr (by omega))
      exact ⟨i,j,fun _ => ⟨a,b⟩⟩
    exact ⟨0,0,fun a => (q a).elim⟩
  choose I J f using w
  let Y := S.image (fun y => skew y (h/8) (I y) (J y))
  have un {d y m n : ℕ} (a : First d y m) (b : First d y n) : m=n := by
    exact le_antisymm (le_of_not_gt fun g => a.2 _ g b.1) (le_of_not_gt fun g => b.2 _ g a.1)
  have v : Covers h x (h/2) Y := by
    intro y q i j a b
    obtain ⟨r,s⟩ := f y q
    rw [un a r,un b s]
    exact Finset.mem_image_of_mem _ q
  refine ⟨Y,?_,p.2.1 Y v⟩
  intro z
  constructor
  · intro t
    obtain ⟨y,q,rfl⟩ := Finset.mem_image.mp t
    exact ⟨y,q,_,_,(f y q).1,(f y q).2,rfl⟩
  · rintro ⟨y,q,i,j,a,b,rfl⟩
    exact v y q i j a b
#print axioms exactLabels
end LeftTransition
