-- Lean 4.30.0-rc2. Polynomial extraction of a synchronised subfamily on one arm.
import GuardLinkApart
namespace GuardLinkCohort
open GuardDualTable GuardLinkFan GuardLinkSuffix GuardLinkRestart GuardLinkTwinKeys
open GuardLinkCollapse GuardLinkApart GuardLinkTernary IslandRestart CrossScale Clock24 Finset Classical
noncomputable section
variable {n : ℕ} {F : Data n} {j r k : Fin (n+1)} {L R : Finset ℕ} {z : ℕ}
variable {D : ℕ → Port n} {i : ℕ → ℕ} {V : Finset ℕ}
def cost (n : ℕ) := (cap n+1)*((cap n+1)*(5*cap n+1))
def Sync (d c : ℕ) (D : ℕ → Port n) (i : ℕ → ℕ) (V : Finset ℕ) :=
  ∃ t≤cap n, ∃ u≤cap n,
    (∀ v∈V, First d (src (D v)+c) t ∧ First d (raw (D v) (i v)+c) u) ∧
    (∀ v∈V, ∀ w∈V,
      run (raw (D v) (i v)+c) u=run (raw (D w) (i w)+c) u ∧
      odds (raw (D v) (i v)+c) u=odds (raw (D w) (i w)+c) u ∧
      odds (src (D v)+c) t=odds (src (D w)+c) t ∧
      (v≠w → src (D v)≤src (D w) → run (src (D v)+c) t+gap n<run (src (D w)+c) t))
theorem time (l : F.h k<F.h r) {P : Port n} {v} (g : Chosen F j r k L R z v P)
    {x} (t : x∈P.S) {c : ℕ} (b : c≤1) :
    ∃ u≤cap n, First (depth n (F.h k)) (raw P x+c) u := by
  obtain ⟨A,K,M,_,_⟩ := labels g t
  obtain ⟨p,q⟩ := reaches (k:=P.c) (j:=P.b) A (by omega)
  rw [K] at p q
  have f := Nat.mul_le_mul_left 6 (A.2 P.b).1.2
  interval_cases c
  · obtain ⟨u,e,h⟩ := existsFirst p
    exact ⟨u,e.trans ((A.2 P.b).2.2.2.2.1.trans f),h⟩
  obtain ⟨u,e,h⟩ := existsFirst q
  exact ⟨u,e.trans ((A.2 P.b).2.2.2.2.2.1.trans f),h⟩
private theorem pick {α : Type} [DecidableEq α] {B : Finset α} {V : Finset ℕ} {tag : ℕ → α} {m : ℕ}
    (h : ∀ v∈V, tag v∈B) (u : B.card*m<V.card) :
    ∃ y∈B, m<(V.filter fun v => tag v=y).card := by
  by_contra! e
  apply u.not_ge
  calc
    V.card ≤ (B.biUnion fun y => V.filter fun v => tag v=y).card :=
      card_le_card (fun v q => mem_biUnion.mpr ⟨_,h v q,mem_filter.mpr ⟨q,rfl⟩⟩)
    _ ≤ _ := card_biUnion_le.trans (by rw [←smul_eq_mul,←sum_const];exact sum_le_sum e)
theorem extract (a : 2^128≤n) (l : F.h k<F.h r) (h : ∀ v∈V, Chosen F j r k L R z v (D v))
    {y} (s : ∀ v∈V, i v∈(D v).S ∧ low (D v) (i v)=y) {c m : ℕ}
    (b : c≤1) (p : cost n*m<V.card) :
    ∃ W⊆V, m<W.card ∧ Sync (depth n (F.h k)) c D i W := by
  choose! t T P using fun v q => time l (h v q) (h v q).2.1 b
  choose! u U Q using fun v q => time l (h v q) (s v q).1 b
  let tag := fun v => (t v,u v,run (raw (D v) (i v)+c) (u v)%(5*cap n+1))
  let B := range (cap n+1) ×ˢ (range (cap n+1) ×ˢ range (5*cap n+1))
  have H (v) (q : v∈V) : tag v∈B := mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (T v q)),
    mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (U v q)),mem_range.mpr (Nat.mod_lt _ (by omega))⟩⟩
  obtain ⟨⟨t0,u0,r0⟩,g,e⟩ := pick H
    (show B.card*m<V.card by simpa only [B,card_product,card_range] using p)
  let W := V.filter fun v => tag v=(t0,u0,r0)
  have A : t0≤cap n := Nat.le_of_lt_succ (mem_range.mp (mem_product.mp g).1)
  have C : u0≤cap n := Nat.le_of_lt_succ (mem_range.mp (mem_product.mp (mem_product.mp g).2).1)
  have get (v) (q : v∈W) :
      First (depth n (F.h k)) (src (D v)+c) t0 ∧
      First (depth n (F.h k)) (raw (D v) (i v)+c) u0 ∧
      run (raw (D v) (i v)+c) u0%(5*cap n+1)=r0 := by
    obtain ⟨r,f⟩ := mem_filter.mp q
    obtain ⟨k0,s0⟩ := Prod.mk.inj f
    obtain ⟨k1,s1⟩ := Prod.mk.inj s0
    rw [←k0,←k1]
    exact ⟨P v r,Q v r,s1⟩
  refine ⟨W,filter_subset ..,e,t0,A,u0,C,fun v q => ⟨(get v q).1,(get v q).2.1⟩,?_⟩
  intro v q w f
  have x := (mem_filter.mp q).1
  have o := (mem_filter.mp f).1
  obtain ⟨p1,p2,p3⟩ := get v q
  obtain ⟨q1,q2,q3⟩ := get w f
  have z0 := (s v x).2.trans (s w o).2.symm
  have L0 := short (by omega) l (h v x) (h w o) (s v x).1 (s w o).1 z0
  have R0 := short (by omega) l (h w o) (h v x) (s w o).1 (s v x).1 z0.symm
  exact ⟨GuardLinkCollapse.decode p2 q2 C (by omega) (by omega) (p3.trans q3.symm),
    same p2 q2,same p1 q1,fun ne r => apart a l (h v x) (h w o) ne r A p1 q1⟩
#print axioms extract
end
end GuardLinkCohort
