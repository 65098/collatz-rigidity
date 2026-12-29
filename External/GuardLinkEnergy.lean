-- Lean 4.30.0-rc2. Exact triangular savings and actual pair energy.
import GuardLinkMean
namespace GuardLinkEnergy
open GuardLinkMean GuardDualTable GuardLinkFan GuardLinkSuffix GuardLinkCost GuardLinkTwinKeys
open GuardLinkBinCost IslandPortRatioLevels Finset Classical
noncomputable section
variable {n : ℕ} {F : Data n} {j r k : Fin (n+1)} {L R : Finset ℕ} {z : ℕ}
variable {D : ℕ → Port n}
theorem inject {B : Finset ℕ} (a : 2^128≤n) (l : F.h k<F.h r)
    (h : ∀ v∈R, Chosen F j r k L B z v (D v)) :
    Set.InjOn (fun v => src (D v)) R := by
  intro v p w q e
  obtain ⟨C,K,M,T,_⟩ := labels (h v p) (h v p).2.1
  obtain ⟨G,J,N,U,_⟩ := labels (h w q) (h w q).2.1
  change src (D v)=src (D w) at e
  unfold src at e
  have Z := GuardLinkRestart.force (j:=(D v).b) (J:=(D w).b) a C G (by omega) (by omega)
    (K.trans J.symm) (T.trans U.symm) (by rw [e];omega) (by rw [e];omega)
  exact (h v p).2.2.2.2.1.symm.trans (Z.trans (h w q).2.2.2.2.1)
def bill (F : Data n) (r k : Fin (n+1)) (D : ℕ → Port n) (R : Finset ℕ)
    (b : ℕ) (f : ℕ → ℕ → ℕ) := ∑ v∈R, (2*price F r k D R b f v-1)
theorem triangle (F : Data n) (r k : Fin (n+1)) (D : ℕ → Port n) (R : Finset ℕ)
    (b : ℕ) (f : ℕ → ℕ → ℕ) (inj : Set.InjOn (fun v => src (D v)) R) :
    bill F r k D R b f + (R.card-b)^2 ≤ R.card^2 := by
  induction R using Finset.strongInductionOn with
  | _ R ih =>
    by_cases p : R.Nonempty
    · obtain ⟨x,u,m⟩ := exists_min_image R (fun v => src (D v)) p
      have E : ∀ v∈R.erase x, nearby F r k D R v=nearby F r k D (R.erase x) v := by
        intro v t
        have A := mem_erase.mp t
        have l : src (D x)<src (D v) :=
          lt_of_le_of_ne (m v A.2) (fun e => A.1 (inj A.2 u e.symm))
        ext w
        simp only [nearby,mem_filter,mem_erase]
        constructor
        · rintro ⟨a,b,c⟩
          exact ⟨⟨fun e => by subst w;omega,a⟩,b,c⟩
        exact fun h => ⟨h.1.2,h.2⟩
      have H := ih _ (erase_ssubset u) (inj.mono (coe_subset.mpr (erase_subset _ _)))
      have eq : bill F r k D R b f=bill F r k D (R.erase x) b f+(2*price F r k D R b f x-1) := by
        unfold bill
        rw [←sum_erase_add R _ u]
        congr 1
        apply sum_congr rfl
        intro v t
        unfold price
        rw [E v t]
      have K : price F r k D R b f x≤b := (min_le_right ..).trans (min_le_right ..)
      have L : price F r k D R b f x≤R.card :=
        (min_le_left ..).trans (card_filter_le ..)
      rw [eq,←card_erase_add_one u]
      rw [←card_erase_add_one u] at L
      by_cases c : b≤(R.erase x).card
      · rw [show (R.erase x).card+1-b=(R.erase x).card-b+1 by omega]
        have t : 2*price F r k D R b f x-1+2*((R.erase x).card-b)≤2*(R.erase x).card := by omega
        nlinarith only [t,H]
      rw [Nat.sub_eq_zero_of_le (by omega : (R.erase x).card+1≤b)]
      have t : 2*price F r k D R b f x-1≤2*(R.erase x).card+1 := by omega
      nlinarith only [t,H,Nat.zero_le (((R.erase x).card-b)^2)]
    simp [not_nonempty_iff_eq_empty.mp p,bill]
#print axioms triangle
end
end GuardLinkEnergy
