-- Lean 4.30.0-rc2. The same positive lift at a whole sequence of depths.
import IslandPortMulti
import IslandPortOddFloor
import ExplicitStart
namespace IslandPortLiftPath
open IslandRestart IslandPortOddFloor StripExtensions Clock24 CrossScale Classical
noncomputable section
theorem slack {x t u : ℕ} (b : t≤u) : odds x u+t≤odds x t+u := by
  induction u,b using Nat.le_induction with
  | base => exact le_rfl
  | succ u _ ih => rw [odds];omega

theorem duration {x D t : ℕ} (p : First D x t) : odds x t+D≤t := by
  have e := (Nat.mul_le_mul_right (2^D) (Nat.pow_le_pow_left (by decide : 2≤3) (odds x t))).trans p.1
  rw [← pow_add] at e
  exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp e

theorem space {x D E t u L : ℕ} (p : First D x t) (q : First E x u)
    (l : D+L≤E) : t+L≤u := by
  have a := duration q
  have e : Hit D x (u-L) := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos L)
    rw [← pow_add,Nat.sub_add_cancel (by omega : L≤u),mul_assoc,← pow_add]
    exact (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0<3) (mono (Nat.sub_le u L)))
      (Nat.pow_le_pow_right (by decide : 0<2) l)).trans q.1
  by_contra! h
  exact p.2 _ (by omega : u-L<t) e

theorem pair {g D x : ℕ} (w : Full (2*g) (2*g) g x (x+1)) (a : g<D) (b : D≤2*g) :
    First D x D ∧ ∃ j, First D (x+1) j ∧ D+g≤j ∧ j≤18*g := by
  have z := duration w.1.1
  have o := w.1.2.2
  have f : odds x D=0 := by have := mono (x:=x) b;omega
  have e : First D x D := by
    refine ⟨by simp [Hit,f],?_⟩
    intro u l t
    exact (Nat.pow_lt_pow_right (by decide : 1<2) l).not_ge
      ((Nat.le_mul_of_pos_left _ (by positivity : 0<3^odds x u)).trans t)
  obtain ⟨d,c,r,_,_,h,_⟩ := w.2.2
  have hit : Hit D (x+1) (2*g+d) :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0<2) b)).trans h.firstR.1
  have ex : ∃ t, Hit D (x+1) t := ⟨_,hit⟩
  let j := Nat.find ex
  have u : First D (x+1) j := ⟨Nat.find_spec ex,fun _ l => Nat.find_min ex l⟩
  have v : j≤2*g+d := Nat.find_min' ex hit
  have m := duration u
  have A : 2*g≤j := by
    by_contra! q
    have := slack (x:=x+1) q.le
    omega
  have := mono (x:=x+1) A
  exact ⟨e,j,u,by omega,by omega⟩
#print axioms pair
#print axioms space
end
end IslandPortLiftPath
