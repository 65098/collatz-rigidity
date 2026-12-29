import AdjacentSmall
import OrbitBirth

namespace GapsOften
open AdjacentSmall PrimitiveRoots OddCharge WordCover Classical

open CrossScale Clock24 ChargeLanding

def Admissible (h x : Nat) := OrbitBirth.Island x ∨
  (0 < gap (2*x) (h+1) ∧ 0 < gap (2*x+1) (h+1))

private theorem earlier {x t h R : Nat} (u : t≤h) (p : 0 < gap x (h+1))
    (w : gap x t ≤ R) : active R t (x%2^t) := by
  have a := (DeepFork.shadow (x%2^t) (x/2^t) t).1
  have b := (DeepFork.shadow (x%2^t+1) (x/2^t) t).1
  rw [Nat.mod_add_div] at a
  rw [Nat.add_right_comm,Nat.mod_add_div] at b
  refine ⟨?_,by unfold gap at *; rwa [a,b] at w⟩
  by_cases e : run x t = run (x+1) t
  · intro f
    have z := a.trans (f.2.trans b.symm)
    have q : odds x (h+1) = odds (x+1) (h+1) := by
      rw [← Nat.add_sub_of_le (show t ≤ h+1 by omega), splitOdds,
        splitOdds (x+1),e,z]
    unfold gap at p
    omega
  exact SummitResidue.project e

def Small (K : Nat → Nat) (t x : Nat) :=
  gap (2*x) t ≤ K t ∨ gap (2*x+1) t ≤ K t

noncomputable def occ (K : Nat → Nat) (h x : Nat) :=
  tally (fun t => h≤2*t ∧ Small K t x) (h+1)

def exception (K : Nat → Nat) (h c x : Nat) :=
  2^h≤x ∧ Admissible h x ∧ h+1≤c*occ K h x

theorem layer (K : Nat → Nat) (h t : Nat) (u : t≤h) :
    tally (fun x => Admissible h x ∧ h≤2*t ∧ Small K t x) (2*2^h) ≤
      if h≤2*t then 2^(h+2-t)*tally (active (K t) t) (2^t) else 0 := by
  by_cases e : h≤2*t
  · rw [if_pos e]
    have q := repeatCount (active (K t) t) (2^t) (Nat.two_pow_pos _) (2^(h+2-t))
    rw [← Nat.pow_add,Nat.sub_add_cancel (by omega)] at q
    rw [← q]
    apply Nat.le_trans _ (Nat.le_of_eq (Nat.one_mul _))
    apply sumCover _ _ (fun j x => 2*x≤j ∧ j≤2*x+1)
    · rintro x l ⟨p,_,w⟩
      have r : 2*x+1 < 2^(h+2) := by rw [Nat.pow_add,show 2^2=4 by decide];omega
      rcases w with w|w
      · exact ⟨2*x,by omega,p.elim (fun a => charge (both a).1 w) (fun a => earlier u a.1 w),by omega⟩
      exact ⟨2*x+1,r,p.elim (fun a => charge (both a).2 w) (fun a => earlier u a.2 w),by omega⟩
    · intro j _ _
      apply FloorUnion.cover _ (fun _ x => 2*x≤j ∧ j≤2*x+1)
      · exact fun _ _ p => ⟨0,by decide,p⟩
      · intro _ _ _ _ _ _ a b;omega
  · simp [e,tally,bit,Competition.empty]

theorem bound (K : Nat → Nat) (h c : Nat) :
    (h+1)*tally (exception K h c) (2*2^h) ≤
      c * bill (fun t => if h≤2*t then 2^(h+2-t)*tally (active (K t) t) (2^t) else 0) (h+1) := by
  let f := fun x t => bit (Admissible h x ∧ h≤2*t ∧ Small K t x)
  have a : (h+1)*tally (exception K h c) (2*2^h) ≤
      c * bill (fun x => bill (f x) (h+1)) (2*2^h) := by
    unfold tally
    rw [← TripleAverage.scale,← TripleAverage.scale]
    apply HubVariance.mono
    intro x _
    by_cases p : exception K h c x
    · simp only [bit,if_pos p,Nat.mul_one]
      simpa only [f,p.2.1,true_and,occ,tally] using p.2.2
    · simp [bit,p]
  rw [TripleAverage.swap f] at a
  apply Nat.le_trans a
  apply Nat.mul_le_mul_left
  apply HubVariance.mono
  intro t l
  exact layer K h t (by omega)

end GapsOften
