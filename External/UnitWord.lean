import Proofs.WordClock
import SyracuseBalance

/-!
Inverse words are read starting at the target y. The chronological encoding
in Proofs.WordClock is read in the opposite order. Fixing the total shortcut
clock makes the endpoint map injective, without a parity assumption on y.
-/
namespace UnitWord
open Finset SyracuseBalance Competition.WordClock
noncomputable section

def legal (y : ℕ) (w : List ℕ) : Prop := valid y w.reverse

def endpoint (y : ℕ) (w : List ℕ) : ℕ := decode y w.reverse

theorem recover {y : ℕ} {w : List ℕ} (h : legal y w) :
    encode (endpoint y w) w.sum = w.reverse := by
  simpa only [List.sum_reverse,endpoint] using (pathClock (rebuild y w.reverse h)).2.2

theorem injective {y : ℕ} {a b : List ℕ} (p : legal y a) (q : legal y b)
    (s : a.sum = b.sum) (e : endpoint y a = endpoint y b) : a = b := by
  have h := recover p
  rw [s,e,recover q] at h
  simpa using congrArg List.reverse h.symm

theorem injOn {y s : ℕ} {A : Finset (List ℕ)}
    (h : ∀ w ∈ A, legal y w ∧ w.sum = s) :
    Set.InjOn (endpoint y) A := by
  intro a p b q e
  exact injective (h a p).1 (h b q).1 ((h a p).2.trans (h b q).2.symm) e

/-- Coordinate by block number from L and actual residue (without shifting f). -/
def index (q L x : ℕ) : ℕ × Z q := ((x-L)/3^q, (x : Z q))

theorem index_inj {q L x z : ℕ} (hx : L ≤ x) (hz : L ≤ z)
    (a : index q L x = index q L z) : x=z := by
  have b : (x-L)/3^q = (z-L)/3^q := congrArg Prod.fst a
  have c : (x : Z q) = (z : Z q) := congrArg Prod.snd a
  have d : (x-L)%3^q = (z-L)%3^q :=
    Nat.ModEq.sub_right hx hz ((ZMod.natCast_eq_natCast_iff _ _ _).mp c)
  have g := Nat.mod_add_div (x-L) (3^q)
  rw [b,d,Nat.mod_add_div] at g
  omega

theorem periodic {y s L W : ℕ} {A : Finset (List ℕ)}
    (h : ∀ w ∈ A, legal y w ∧ w.sum = s)
    (r : ∀ w ∈ A, L ≤ endpoint y w ∧ endpoint y w ≤ L+W)
    (q : ℕ) (f : Z q → ℝ) (p : ∀ z, 0 ≤ f z) :
    (∑ w ∈ A, f (endpoint y w)) ≤ (((W/3^q:ℕ) : ℝ)+1) * ∑ z, f z := by
  let g := fun w => index q L (endpoint y w)
  have u : Set.InjOn g A := by
    intro a ha b hb e
    exact injOn h ha hb (index_inj (r a ha).1 (r b hb).1 e)
  have m : A.image g ⊆ range (W/3^q+1) ×ˢ (univ : Finset (Z q)) := by
    intro z a
    obtain ⟨w,t,rfl⟩ := mem_image.mp a
    refine mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ?_),mem_univ _⟩
    exact Nat.div_le_div_right (show endpoint y w - L ≤ W from Nat.sub_le_iff_le_add'.mpr (r w t).2)
  have v := sum_le_sum_of_subset_of_nonneg (f:=fun z : ℕ × Z q => f z.2) m
    (fun z _ _ => p z.2)
  rw [sum_image u,sum_product] at v
  dsimp only at v
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at v
  exact v

#print axioms recover
#print axioms injective
#print axioms periodic
end
end UnitWord
