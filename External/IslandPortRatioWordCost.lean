-- Lean 4.30.0-rc2. Fixed actual suffix, count all possible low residues.
import IslandPortRatioWords
namespace IslandPortRatioWordCost
open IslandPortRatioFour IslandPortRatioRect GuardDualTable GuardLinkRect ForestGateFamily
open StripTriGraph StripTriStamp StripRectThrough Finset Classical
noncomputable section
variable {n : ℕ} {F : Data n} {j r k : Fin (n+1)} {L R : Finset ℕ}
def fits (F : Data n) (j r k : Fin (n+1)) (L R : Finset ℕ) (z u w x : ℕ) :=
  ∃ (D : Data n) (J M K : Fin (n+1)), Witness F j r k L R D J M K ∧
    D.z J=z ∧ word D J u=w ∧ X D J=x

theorem cap (a : 5000≤n) {u : ℕ} (l : u≤cut n) {z w : ℕ} {S : Finset ℕ}
    (p : ∀ x∈S, fits F j r k L R z u w x) :
    S.card≤2^(stop n (F.h k)-gain n) := by
  let B := 2^(stop n (F.h k)-gain n)
  have small {x y} (b : x∈S) (c : y∈S) : y<x+B := by
    obtain ⟨D,J,M,K,⟨d,h,_,e,q,_⟩,t,s,rfl⟩ := p x b
    obtain ⟨E,J',M',K',⟨v,h',_,_,q',_⟩,t',s',rfl⟩ := p y c
    have i := congrArg (fun c : Code => c.1.1) (q.trans q'.symm)
    have := IslandPortRatioFour.close a d v (h.trans h'.symm) i (t.trans t'.symm) l
      (s.trans s'.symm) K
    rwa [e] at this
  rw [← card_range (2^(stop n (F.h k)-gain n))]
  apply card_le_card_of_injOn (fun x => x%B)
  · exact fun _ _ => mem_range.mpr (Nat.mod_lt _ (Nat.two_pow_pos _))
  intro x b y c e
  have z {x y} (b : x∈S) (c : y∈S) (m : x%B=y%B) (d : x<y) : False := by
    have v := Nat.le_of_dvd (by omega : 0 < y-x) ((Nat.modEq_iff_dvd' d.le).mp m)
    have := small b c
    omega
  rcases lt_trichotomy x y with t|t|t
  · exact False.elim (z b c e t)
  · exact t
  exact False.elim (z c b e.symm t)

def candidates (F : Data n) (j r k : Fin (n+1)) (L R : Finset ℕ) (z u w : ℕ) :=
  (range (2^(F.h j+1))).filter (fits F j r k L R z u w)
theorem price (a : 5000≤n) {u : ℕ} (l : u≤cut n) (z : ℕ) (W : Finset ℕ) :
    (((W.biUnion (candidates F j r k L R z u)).image (·%2^stop n (F.h k)))).card ≤
      W.card*2^(stop n (F.h k)-gain n) := by
  apply card_image_le.trans
  apply card_biUnion_le.trans
  rw [← smul_eq_mul,← sum_const]
  exact sum_le_sum fun w _ => cap a l (F:=F) (j:=j) (r:=r) (k:=k) (L:=L) (R:=R)
    (z:=z) (w:=w) fun _ e => (mem_filter.mp e).2
#print axioms price
end
end IslandPortRatioWordCost
