-- Lean 4.30.0-rc2. A whole box, including both arms, uses one scalar code.
import IslandPortRatioQuietDiameter
namespace IslandPortRatioQuietVector
open IslandPortRatioPalette ForestPoolPairs ForestHiddenPrefix StripPoolSample StripPoolBlind
open GuardLinkJumpBox GuardLinkPoolPhase GuardLinkJumpNetwork GuardLinkQuietOrder
open GuardLinkJumpExtreme Finset Classical GuardLinkQuietGrid GuardLinkQuietActive
open IslandPortRatioQuietDiameter
noncomputable section
variable {n d w O T : ℕ} {f : ℕ → Sample n} {r : ℕ → ℕ → ℕ} {E W A B : Finset ℕ}
    {x y a : ℕ} {i j : Arm n}
def vec (f : ℕ → Sample n) (r : ℕ → ℕ → ℕ) (a O T w : ℕ) (i : Arm n) (x : ℕ) :=
  fun j : {j : Arm n // Box (F f a) O T w j} => potential f r a O T w i j.val x
theorem flat {z v : ℤ} (D : v ∣ z) (h : |z|<v) : z=0 := by
  by_contra e
  have p : v ∣ |z| := by rcases abs_choice z with l|l <;> rw [l] <;> first | exact D | exact dvd_neg.mpr D
  exact h.not_ge (Int.le_of_dvd (abs_pos.mpr e) p)
theorem decode (p : ∀ m∈E,real (F f m)) (g : ∀ z∈W, RowsAt f z E (r z))
    (k : ∀ m∈E,∀ q∈E,key (F f m)=key (F f q))
    (R : Rules f r E W d) (M : a∈E) (l : 3*w≤d)
    (b : Box (F f a) O T w i)
    (u : A⊆W) (v : B⊆W) (H : Grid f r E A B) (h : Hot f r E A B i)
    (X : x∈A∪B) (Y : y∈A∪B)
    (e : weight (F f a) O T w i ∣ V f r a i x-V f r a i y) :
    vec f r a O T w i x=vec f r a O T w i y := by
  funext j
  apply sub_eq_zero.mp
  apply flat _ (diameter p g k R M l b j.property u v H h X Y)
  unfold potential
  rw [sub_sub_sub_comm,←mul_sub,←mul_sub]
  exact dvd_sub (dvd_mul_right ..) (dvd_mul_of_dvd_right e _)
theorem kernel {α β : Type} [DecidableEq α] [DecidableEq β] {U : Finset ℕ} {a : ℕ → α} {b : ℕ → β}
    (h : ∀ x∈U,∀ y∈U,b x=b y → a x=a y) : (U.image a).card≤(U.image b).card := by
  have s : ∀ z∈U.image a,∃ x∈U,a x=z := fun _ t => mem_image.mp t
  choose! r u v using s
  apply card_le_card_of_injOn (fun z => b (r z))
  · exact fun z t => mem_image_of_mem _ (u z t)
  intro x X y Y e
  exact (v x X).symm.trans ((h _ (u x X) _ (u y Y) e).trans (v y Y))
theorem count (p : ∀ m∈E,real (F f m)) (g : ∀ z∈W, RowsAt f z E (r z))
    (k : ∀ m∈E,∀ q∈E,key (F f m)=key (F f q))
    (R : Rules f r E W d) (M : a∈E) (l : 3*w≤d)
    (b : Box (F f a) O T w i)
    (u : A⊆W) (v : B⊆W) (H : Grid f r E A B) (h : Hot f r E A B i) :
    ((A∪B).image (vec f r a O T w i)).card ≤ (weight (F f a) O T w i).toNat := by
  let D := (weight (F f a) O T w i).toNat
  have pos : 0<weight (F f a) O T w i := (factor b 0 0).1
  have P : 0<D := by unfold D;omega
  let t := fun x => value (F f a) i.1 i.2 (r x a)%D
  have c : ((A∪B).image (vec f r a O T w i)).card≤((A∪B).image t).card := by
    apply kernel
    intro x X y Y e
    apply decode p g k R M l b u v H h X Y
    have q := Nat.modEq_iff_dvd.mp (show Nat.ModEq D (value (F f a) i.1 i.2 (r y a))
      (value (F f a) i.1 i.2 (r x a)) from e.symm)
    rw [show (D:ℤ)=weight (F f a) O T w i from Int.toNat_of_nonneg pos.le] at q
    exact q
  have sub : (A∪B).image t ⊆ range D := image_subset_iff.mpr fun _ _ => mem_range.mpr (Nat.mod_lt _ P)
  exact c.trans ((card_le_card sub).trans (card_range D).le)
#print axioms count
end
end IslandPortRatioQuietVector
