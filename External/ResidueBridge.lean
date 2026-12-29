import ResidueBudget
namespace ResidueBridge
open Finset Classical NearLanding NearSites CrossScale FluxSites FluxHeight HeightGain
open ResidueLoad ResidueClip ResidueBand ResidueBudget
noncomputable section
variable {n k b D C M Q m : ℕ}

/-- Any set covering the genuine exceptions among the selected sites.
    The covering need only hold on the cuts used for the estimate. -/
def Covers (n k D C : ℕ) (A : Family) :=
  Bounded A ∧ ∀ b ∈ cuts n k, residual n k b D C ⊆ A b

theorem bounded (z : ℕ) (h : z ∈ selected n k 0 b D C) : z ∈ Ico 1 (1+2^b) := by
  obtain ⟨a,e⟩ := mem_Icc.mp (mem_filter.mp (sub _ _ _ _ _ _ h)).1
  exact mem_Ico.mpr ⟨(Nat.two_pow_pos _).trans_le a,by omega⟩

theorem genuine (n k D C : ℕ) : Covers n k D C (fun b => residual n k b D C) :=
  ⟨fun _ _ h => bounded _ (mem_filter.mp h).1,fun _ _ => Subset.rfl⟩

/-- The height can depend on the shell, the site, and even the endpoint. -/
def pending (n k D C : ℕ) (J : ℕ → ℕ → ℕ) (b : ℕ) :=
  (selected n k 0 b D C).filter fun z => ¬ Safe (J b z) (run z b)

theorem pendingCover (n k D C : ℕ) (J : ℕ → ℕ → ℕ) :
    Covers n k D C (pending n k D C J) := by
  refine ⟨fun _ _ h => bounded _ (mem_filter.mp h).1,?_⟩
  intro b _ z h
  obtain ⟨a,e⟩ := mem_filter.mp h
  refine mem_filter.mpr ⟨a,?_⟩
  rintro ⟨t,h,_⟩
  exact e ((WordCover.reach z b).mpr ⟨t,h⟩)

theorem lower (bad : ∃ x, 0 < x ∧ ¬GateTest.Converges x) :
    ∃ D C L : ℕ, ∀ n k : ℕ, L < k → k*k+k ≤ n → ∀ A, Covers n k D C A →
      ∀ b ∈ cuts n k, 2^b ≤ (4*C+1)*(A b).card := by
  obtain ⟨D,C,L,f⟩ := FluxCertificate.lower bad
  refine ⟨D,C,L,?_⟩
  intro n k l d A h b B
  obtain ⟨H,_,a⟩ := FluxCertificate.finish n k b D C
  have u := f n k l d H b B
  rw [a H le_rfl] at u
  exact u.trans (Nat.mul_le_mul (by omega) (card_le_card (h.2 b B)))

theorem necessary (bad : ∃ x, 0 < x ∧ ¬GateTest.Converges x) :
    ∃ D C L M Q m : ℕ, Good (4*C+1) M Q m ∧
      ∀ n k : ℕ, L < k → k*k+k ≤ n → n ≤ 2*(k*k) →
      ∀ A, Covers n k D C A →
      (k:ℝ)+1 ≤ 4*((4*C+1:ℕ):ℝ)*3^m*support A n k M Q m := by
  obtain ⟨D,C,L,f⟩ := lower bad
  obtain ⟨m,g⟩ := ResidueBudget.choose (4*C+1) (by omega)
  refine ⟨D,C,L,_,_,m,g,?_⟩
  intro n k l d v A h
  exact extract h.1 d v (by omega) g (f n k l d A h)

/-- Finite version retaining the actual smaller endpoints, with a separate
    certification height on each shell. -/
theorem transfer (g : Good (8*C+1) M Q m) (p : 0 < k) (d : k*k+k ≤ n)
    (v : n ≤ 2*(k*k)) (J : ℕ → ℕ)
    (h : 4*((8*C+1:ℕ):ℝ)*3^m*
      support (fun b => FluxRemainder.rest n k (J b) b D C) n k M Q m < (k:ℝ)+1) :
    ∃ b ∈ cuts n k, 8*C*(FluxRemainder.rest n k (J b) b D C).card < 2^b := by
  by_contra! a
  apply h.not_ge
  refine extract (fun _ _ z => bounded _ (mem_filter.mp z).1) d v p g ?_
  intro b B
  exact (a b B).trans (Nat.mul_le_mul_right _ (by omega))
#print axioms necessary
end
end ResidueBridge
