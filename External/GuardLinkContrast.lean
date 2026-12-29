-- Lean 4.30.0-rc2. Explicit ternary resolution on each synchronised arm.
import GuardLinkLoss
namespace GuardLinkContrast
open GuardDualTable GuardLinkFan GuardLinkSuffix GuardLinkRestart GuardLinkTwinKeys
open GuardLinkCollapse GuardLinkApart GuardLinkCohort GuardLinkLocalBins GuardLinkLoss
open ForestGateFamily ForestGateUniversal IslandRestart CrossScale Clock24 OddCharge Finset Classical
noncomputable section
variable {n : ℕ} {F : Data n} {j r k : Fin (n+1)} {L R : Finset ℕ} {z : ℕ}
def prec (n m k : ℕ) := m-k+6*((n+2).log2+1)+6
theorem enough {m k : ℕ} (a : 5000≤n) (p : InBlock k n) (l : InBlock m n) :
    5*budget n m k < 3^prec n m k ∧ prec n m k≤GuardPackShape.base n := by
  constructor
  · apply lt_of_lt_of_le _ (Nat.pow_le_pow_left (show 2≤3 by decide) (prec n m k))
    have A := Nat.pow_le_pow_left (Nat.lt_log2_self (n:=n+2)).le 6
    rw [←pow_mul,mul_comm ((n+2).log2+1)] at A
    have B := Nat.two_pow_pos (m-k)
    have C := Nat.two_pow_pos (6*((n+2).log2+1))
    have G := Nat.mul_le_mul_left (2^(m-k)) A
    have E := Nat.mul_le_mul_right ((n+2)^6) B
    have H := Nat.mul_le_mul_left (2^(m-k)) C
    unfold prec budget cap
    rw [pow_add,pow_add]
    nlinarith only [A,G,E,H,B,C]
  have l0 := Nat.pow_le_pow_left (show 1000*(n+2)≤1001*(n+1) by omega) 6
  rw [mul_pow,mul_pow] at l0
  have z0 : 100*(n+1)≤(n+1)^6 := by
    rw [show 6=5+1 from rfl,pow_succ]
    exact Nat.mul_le_mul_right _ ((by decide : 100≤5000^5).trans (Nat.pow_le_pow_left (by omega) 5))
  have := p.1
  have := l.2
  have := Nat.log2_le_self (n+2)
  unfold prec GuardPackShape.base
  omega
variable {D : ℕ → Port n} {i : ℕ → ℕ} {V : Finset ℕ}
theorem contrast (a : 2^128≤n) (l : F.h k<F.h r) (d : Ok F)
    (h : ∀ v∈V, Chosen F j r k L R z v (D v))
    {y} (s : ∀ v∈V, i v∈(D v).S ∧ low (D v) (i v)=y)
    {c} (b : c≤1) (sy : Sync (depth n (F.h k)) c D i V) :
    ∃ t≤cap n, ∃ u≤cap n,
      (∀ v∈V, First (depth n (F.h k)) (src (D v)+c) t ∧
        First (depth n (F.h k)) (raw (D v) (i v)+c) u) ∧
      ∀ q≤GuardPackShape.base n, 5*budget n (F.h r) (F.h k)<3^q →
      Set.InjOn (fun v => loss (src (D v)+c) t%3^q) V ∧
      (V.image fun v => loss (raw (D v) (i v)+c) u%3^q).card≤1 := by
  obtain ⟨t,T,u,U,P,G⟩ := sy
  refine ⟨t,T,u,U,P,?_⟩
  intro q e B
  have O (v) (r0 : v∈V) (x) (g : x∈(D v).S)
      {t} (p : First (depth n (F.h k)) (raw (D v) x+c) t) : q≤odds (raw (D v) x+c) t := by
    have I := (labels (h v r0) g).1
    exact e.trans (bothDeep (by omega) (I.2 (D v).b).1 (d.2 k).1 (I.2 _).2.1 b p)
  have sep (v) (m : v∈V) (w) (o : w∈V) (ne : v≠w) (r0 : src (D v)≤src (D w)) :
      loss (src (D v)+c) t%3^q≠loss (src (D w)+c) t%3^q := by
    have X := diameter a l (h w o) (h v m) (s w o).1 (s v m).1 ((s w o).2.trans (s v m).2.symm)
    have Y := GuardLinkLoss.bound (by omega) (d.2 k).1 l
    have Z := (G v m w o).2.2.2 ne r0
    exact separate (U:=budget n (F.h r) (F.h k)) (P v m).1 (P w o).1 (T.trans (Nat.le_add_right ..)) B
      (O v m (D v).i (h v m).2.1 (P v m).1) (by omega) (by omega)
  constructor
  · intro v m w o r0
    by_contra ne
    rcases le_total (src (D v)) (src (D w)) with r|r
    · exact sep v m w o ne r r0
    exact sep w o v m (Ne.symm ne) r r0.symm
  apply card_le_one.mpr
  intro x m r0 o
  obtain ⟨v,v0,rfl⟩ := mem_image.mp m
  obtain ⟨w,w0,rfl⟩ := mem_image.mp o
  have H := residue (O v v0 _ (s v v0).1 (P v v0).2)
  rw [(G v v0 w w0).1] at H
  exact H.trans (residue (O w w0 _ (s w w0).1 (P w w0).2)).symm
#print axioms enough
#print axioms contrast
end
end GuardLinkContrast
