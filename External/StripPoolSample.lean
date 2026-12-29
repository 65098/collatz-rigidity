-- Lean 4.30.0-rc2. Sample real rows in either branch. Charge the entire trace of each sampled row.
import StripPoolTrace
namespace StripPoolSample
open GuardDualTable GuardLinkFan GuardLinkSuffix GuardLinkCost GuardLinkCohort
open ForestCommonFan GuardLinkRestart IslandPortRatioTicks Finset Classical
open StripPoolFork StripPoolTrace StripPoolCharge StripNearTest StripFuzzySpan StripPreSpan
open ForestGateFamily
noncomputable section
structure FanData (n : ℕ) where
  U : Finset ℕ
  F : Data n
  j : Fin (n+1)
  r : Fin (n+1)
  k : Fin (n+1)
  L : Finset ℕ
  R : Finset ℕ
  z : ℕ
  D : ℕ → Port n
variable {n : ℕ}
def Good (Q : FanData n) := Q.U.card≤room n ∧ Fan Q.U Q.F Q.j Q.r Q.k Q.L Q.R Q.z Q.D
def costA (n : ℕ) := 2^(n/16)*(N n-1)+1
def costB (n : ℕ) := (2^(n/16)+1)*3
def Large (Q : FanData n) := costA n≤(used Q.R Q.D).card
def Rows (Q : FanData n) (I : Finset (ℕ × ℕ)) :=
  ∀ e∈I, e.1∈Q.R ∧ e.2∈(Q.D e.1).S
abbrev Sample (n : ℕ) := FanData n × Finset (ℕ × ℕ)
def lot (P : Sample n) := P.2.biUnion fun e => trace ((P.1.D e.1).D e.2)
def Valid (P : Sample n) := Good P.1 ∧ Rows P.1 P.2
def Apart (n : ℕ) (y z : ℕ) := ¬Around y z (tol n-1)
def Packs (m : ℕ) (kind : Sample n → Prop) :=
  ∃ f : ℕ → Sample n, (∀ i<m, Valid (f i) ∧ kind (f i)) ∧
  ∀ i<m, ∀ j<m, i≠j → ∀ y∈lot (f i), ∀ z∈lot (f j), Apart n y z
theorem facts {P : Sample n} (p : Valid P) {e} (u : e∈P.2) :
    Ok ((P.1.D e.1).D e.2) ∧ StripPoolEdge.Clean P.1.U ((P.1.D e.1).D e.2) := by
  obtain ⟨a,b⟩ := p.2 e u
  obtain ⟨_,_,_,_,_,_,h,s,_⟩ := p.1.2
  exact ⟨(labels (h _ a) b).1,(s _ a).1.2 _ b⟩
theorem size {P : Sample n} {b : ℕ} (e : P.2.card≤b) : (lot P).card≤b*fee n := by
  apply card_biUnion_le.trans
  apply (sum_le_card_nsmul _ _ (fee n) (fun _ _ => StripPoolTrace.bound _)).trans
  rw [smul_eq_mul];exact Nat.mul_le_mul_right _ e
theorem inside (a : 2^128≤n) {P : Sample n} (p : Valid P) {z} (w : z∈lot P) : z∈shell n := by
  obtain ⟨e,u,v⟩ := mem_biUnion.mp w
  obtain ⟨⟨j,r,d⟩,h,rfl⟩ := mem_image.mp v
  obtain ⟨m,b⟩ := mem_filter.mp h
  have l : r≤1 := Nat.le_of_lt_succ (mem_range.mp (mem_product.mp (mem_product.mp m).2).1)
  have o := (facts p u).1
  have k := (StripPreSpan.size a (o.2 j).1).1
  exact (normal (by omega : 0<height n) (stay a o j l b).2.le).1
theorem pack (a : 2^128≤n) (kind : Sample n → Prop) {m b : ℕ}
    (c : m*(b*fee n)≤room n/2)
    (pick : ∀ U : Finset ℕ,U.card≤room n/2 → ∃ P : Sample n, Valid P ∧ kind P ∧
      P.2.card≤b ∧ U⊆P.1.U) : Packs m kind := by
  have h := ForestPoolPack.pack (lot (n:=n)) (fun P => Valid P ∧ kind P)
    (fun y z => y∈shell n → z∈shell n → Apart n y z)
    (by intro x y q b d e;exact q d b ⟨e.2,e.1⟩) _ _ _ c
  have q (U : Finset ℕ) (u : U.card≤room n/2) :
      ∃ P : Sample n,(Valid P ∧ kind P) ∧ (lot P).card≤b*fee n ∧
        ∀ y∈U,∀ z∈lot P,y∈shell n → z∈shell n → Apart n y z := by
    obtain ⟨P,v,g,l,d⟩ := pick U u
    refine ⟨P,⟨v,g⟩,size l,?_⟩
    intro y t z w s _
    obtain ⟨e,m,r⟩ := mem_biUnion.mp w
    obtain ⟨o,b0⟩ := facts v m
    exact (StripPoolTrace.far a o b0 v.1.1 (d t) s r).2
  obtain ⟨f,g,s⟩ := h q
  exact ⟨f,g,fun i u j v ne y t z w => s i u j v ne y t z w
    (inside a (g i u).1 t) (inside a (g j v).1 w)⟩
#print axioms facts
#print axioms pack
end
end StripPoolSample
