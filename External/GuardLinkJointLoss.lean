-- Lean 4.30.0-rc2. Across any set of shared rows, all arms have the same or adjacent ternary quotients.
import GuardLinkCoupled
namespace GuardLinkJointLoss
open GuardDualTable GuardLinkFan GuardLinkSuffix GuardLinkRestart GuardLinkTwinKeys
open GuardLinkCollapse GuardLinkCohort GuardLinkCoupled IslandPortRatioRelay
open ForestGateFamily CrossScale Clock24 OddCharge Finset Classical
noncomputable section
variable {n : ℕ} {F : Data n} {j r k : Fin (n+1)} {L R V E : Finset ℕ} {z : ℕ}
variable {D : ℕ → Port n} {i : ℕ → ℕ → ℕ}
def quotient (x y t q : ℕ) := corr x y t/(3:ℤ)^(odds x t+q)
theorem near {x y u v t s q : ℕ} (A : run x t=run y t) (B : odds x t=odds y t)
    (C : run u s=run v s) (G : odds u s=odds v s)
    (h : (y:ℤ)-x≤(v:ℤ)-u+3^q) : quotient x y t q≤quotient u v s q+1 := by
  have p : (0:ℤ)<3^q := by positivity
  unfold quotient
  rw [GuardLinkCoupled.exact A B,GuardLinkCoupled.exact C G,pow_add,pow_add,
    ←Int.ediv_ediv_of_nonneg (by positivity),←Int.ediv_ediv_of_nonneg (by positivity),
    Int.mul_ediv_cancel_left _ (by positivity),Int.mul_ediv_cancel_left _ (by positivity)]
  generalize (y:ℤ)-x=X at *
  generalize (v:ℤ)-u=Y at *
  generalize (3:ℤ)^q=M at *
  by_contra! f
  have A1 := Int.emod_add_mul_ediv X M
  have A2 := Int.emod_add_mul_ediv Y M
  have B1 := Int.emod_nonneg X p.ne'
  have B2 := Int.emod_lt_of_pos Y p
  have E := mul_le_mul_of_nonneg_left (show Y/M+2≤X/M by omega) p.le
  linarith only [A1,A2,B1,B2,E,h]
def input (D : ℕ → Port n) (i : ℕ → ℕ → ℕ) (y c v : ℕ) := raw (D v) (i y v)+c
def val (D : ℕ → Port n) (i : ℕ → ℕ → ℕ) (u : ℕ → ℕ → ℕ) (v w q y c : ℕ) :=
  quotient (input D i y c v) (input D i y c w) (u y c) q
theorem joint (a : 2^128≤n)
    (h : ∀ v∈V, Chosen F j r k L R z v (D v))
    (s : ∀ y∈E, ∀ v∈V, i y v∈(D v).S ∧ low (D v) (i y v)=y)
    (sy : ∀ y∈E, ∀ c≤1, Sync (depth n (F.h k)) c D (i y) V) :
    ∃ u : ℕ → ℕ → ℕ,
      (∀ y∈E,∀ c≤1, u y c≤cap n ∧ ∀ v∈V,
        IslandRestart.First (depth n (F.h k)) (input D i y c v) (u y c)) ∧
      ∀ v∈V,∀ w∈V,
      (∀ y∈E,∀ c≤1, corr (input D i y c v) (input D i y c w) (u y c)=
        3^odds (input D i y c v) (u y c)*delta (D v) (D w) (i y v) (i y w)) ∧
      ∀ q : ℕ, (16:ℤ)*2^F.h k≤2^height n*3^q →
      ∀ y∈E,∀ y'∈E,∀ c≤1,∀ b≤1, val D i u v w q y c ≤ val D i u v w q y' b+1 := by
  choose! t T u U P G using sy
  refine ⟨u,fun y e c b => ⟨U y e c b,fun v p => (P y e c b v p).2⟩,?_⟩
  intro v p w r0
  constructor
  · intro y e c b
    have g := G y e c b v p w r0
    unfold input
    rw [GuardLinkCoupled.exact g.1 g.2.1]
    unfold delta
    push_cast
    ring
  intro q m y e y' e' c b b' l
  have g := G y e c b v p w r0
  have f := G y' e' b' l v p w r0
  have A := s y e v p
  have B := s y e w r0
  have C := s y' e' v p
  have J := s y' e' w r0
  have H := coupled a (h v p) (h w r0) A.1 B.1 C.1 J.1 (A.2.trans B.2.symm) (C.2.trans J.2.symm)
  unfold Tight at H
  have Z := (abs_le.mp (le_of_mul_le_mul_left (H.trans m) (by positivity))).2
  apply near g.1 g.2.1 f.1 f.2.1
  unfold delta at Z
  omega
#print axioms joint
end
end GuardLinkJointLoss
