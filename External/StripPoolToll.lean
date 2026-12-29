-- Lean 4.30.0-rc2. Joint bound for the number of points and of distinct labels.
import StripPoolDegree
namespace StripPoolToll
open Finset Classical
noncomputable section
variable {D R H : ℕ} {v b : ℕ → ℕ}
def charge (S : Finset ℕ) (b : ℕ → ℕ) (D R : ℕ) :=
  (S.card-1)*D + ((S.image b).card-1)*(R-D)
theorem pack (S : Finset ℕ) (s : ∀ x∈S,∀ y∈S, x≠y → v x≤v y →
    v x+D≤v y ∧ (b x≠b y → v x+R≤v y))
    (u : ∀ x∈S,∀ y∈S,v x≤v y+H) :
    charge S b D R≤H := by
  induction S using Finset.strongInductionOn generalizing H with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with e|g
    · simp [e,charge]
    obtain ⟨x,p,m⟩ := exists_max_image S v g
    let U := S.erase x
    have le : U⊆S := erase_subset ..
    have hc : S.card=U.card+1 := (card_erase_add_one p).symm
    have eq : S.image b=insert (b x) (U.image b) := by
      rw [←image_insert,show insert x U=S from insert_erase p]
    rcases U.eq_empty_or_nonempty with e|w
    · rw [e] at eq hc
      simp [charge,hc,eq]
    obtain ⟨y,q,r⟩ := exists_max_image U v w
    have step := s y (le q) x p (mem_erase.mp q).1 (m y (le q))
    have sub : U ⊂ S := erase_ssubset p
    have cap := ih U sub (fun i a j c => s i (le a) j (le c))
      (H:=v y+H-v x) (by
        intro i a j c
        have := u x p j (le c)
        have := r i a
        have := u x p y (le q)
        omega)
    have bd := u x p y (le q)
    have pos := card_pos.mpr w
    have pos' := card_pos.mpr (w.image b)
    unfold charge at cap ⊢
    rw [hc,eq,Nat.add_sub_cancel]
    rw [show U.card=U.card-1+1 by omega,Nat.add_mul,one_mul]
    by_cases t : b x∈U.image b
    · rw [insert_eq_of_mem t]
      omega
    rw [card_insert_of_notMem t,Nat.add_sub_cancel]
    have ne : b y≠b x := fun h => t (mem_image.mpr ⟨y,q,h⟩)
    have := step.2 ne
    nth_rw 1 [show (U.image b).card=(U.image b).card-1+1 by omega]
    rw [Nat.add_mul,one_mul]
    omega
#print axioms pack
end
end StripPoolToll
