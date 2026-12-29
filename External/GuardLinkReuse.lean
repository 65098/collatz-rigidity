-- Lean 4.30.0-rc2. Pay the pivot clock once, regardless of the number of shared points.
import GuardLinkFullCount
namespace GuardLinkReuse
open GuardDualTable GuardLinkFan GuardLinkSuffix GuardLinkRestart GuardLinkTwinKeys
open GuardLinkCollapse GuardLinkApart GuardLinkTernary GuardLinkCohort IslandRestart CrossScale Clock24 Finset Classical
noncomputable section
variable {n : ℕ} {F : Data n} {j r k : Fin (n+1)} {L R : Finset ℕ} {z : ℕ}
variable {D : ℕ → Port n} {i : ℕ → ℕ → ℕ} {V E : Finset ℕ}
def per (n : ℕ) := (cap n+1)*(5*cap n+1)
def single (n m : ℕ) := (cap n+1)*per n^m
private theorem pick {α : Type} [DecidableEq α] {B : Finset α} {V : Finset ℕ} {tag : ℕ → α} {m : ℕ}
    (h : ∀ v∈V, tag v∈B) (u : B.card*m<V.card) :
    ∃ y∈B, m<(V.filter fun v => tag v=y).card := by
  by_contra! e
  apply u.not_ge
  calc
    V.card ≤ (B.biUnion fun y => V.filter fun v => tag v=y).card :=
      card_le_card (fun v q => mem_biUnion.mpr ⟨_,h v q,mem_filter.mpr ⟨q,rfl⟩⟩)
    _ ≤ _ := card_biUnion_le.trans (by rw [←smul_eq_mul,←sum_const];exact sum_le_sum e)
theorem one (a : 2^128≤n) (l : F.h k<F.h r)
    (h : ∀ v∈V, Chosen F j r k L R z v (D v))
    (s : ∀ y∈E, ∀ v∈V, i y v∈(D v).S ∧ low (D v) (i y v)=y)
    {c m : ℕ} (b : c≤1) (p : single n E.card*m<V.card) :
    ∃ W⊆V, m<W.card ∧ ∀ y∈E,Sync (depth n (F.h k)) c D (i y) W := by
  choose! t T P using fun v q => time l (h v q) (h v q).2.1 b
  choose! u U Q using fun (y : E) v q => time l (h v q) (s y y.2 v q).1 b
  let B := Fin (cap n+1) × (↥E → Fin (cap n+1) × Fin (5*cap n+1))
  let tag : ℕ → B := fun v => (⟨t v%(cap n+1),Nat.mod_lt _ (by omega)⟩,
    fun y => (⟨u y v%(cap n+1),Nat.mod_lt _ (by omega)⟩,
      ⟨run (raw (D v) (i y v)+c) (u y v)%(5*cap n+1),Nat.mod_lt _ (by omega)⟩))
  have H (v) (_q : v∈V) : tag v∈(univ : Finset B) := mem_univ _
  obtain ⟨⟨t0,G⟩,_,e⟩ := pick H
    (show (univ : Finset B).card*m<V.card by simpa [B,single,per] using p)
  let W := V.filter fun v => tag v=(t0,G)
  refine ⟨W,filter_subset ..,e,?_⟩
  intro y g
  let Y : E := ⟨y,g⟩
  let u0 := (G Y).1.val
  let r0 := (G Y).2.val
  have A : t0.val≤cap n := Nat.le_of_lt_succ t0.isLt
  have C : u0≤cap n := Nat.le_of_lt_succ (G Y).1.isLt
  have get (v) (q : v∈W) :
      First (depth n (F.h k)) (src (D v)+c) t0 ∧
      First (depth n (F.h k)) (raw (D v) (i y v)+c) u0 ∧
      run (raw (D v) (i y v)+c) u0%(5*cap n+1)=r0 := by
    obtain ⟨r,f⟩ := mem_filter.mp q
    have k0 : t v%(cap n+1)=t0.val := congrArg (fun z : B => z.1.val) f
    have k1 : u Y v%(cap n+1)=u0 := congrArg (fun z : B => (z.2 Y).1.val) f
    rw [Nat.mod_eq_of_lt (Nat.lt_succ_of_le (T v r))] at k0
    rw [Nat.mod_eq_of_lt (Nat.lt_succ_of_le (U Y v r))] at k1
    rw [←k0,←k1]
    exact ⟨P v r,Q Y v r,congrArg (fun z : B => (z.2 Y).2.val) f⟩
  refine ⟨t0,A,u0,C,fun v q => ⟨(get v q).1,(get v q).2.1⟩,?_⟩
  intro v q w f
  have x := (mem_filter.mp q).1
  have o := (mem_filter.mp f).1
  obtain ⟨p1,p2,p3⟩ := get v q
  obtain ⟨q1,q2,q3⟩ := get w f
  have z0 := (s y g v x).2.trans (s y g w o).2.symm
  have L0 := short (by omega) l (h v x) (h w o) (s y g v x).1 (s y g w o).1 z0
  have R0 := short (by omega) l (h w o) (h v x) (s y g w o).1 (s y g v x).1 z0.symm
  exact ⟨GuardLinkCollapse.decode p2 q2 C (by omega) (by omega) (p3.trans q3.symm),
    same p2 q2,same p1 q1,fun ne r => apart a l (h v x) (h w o) ne r A p1 q1⟩
theorem extract (a : 2^128≤n) (l : F.h k<F.h r)
    (h : ∀ v∈V, Chosen F j r k L R z v (D v))
    (s : ∀ y∈E, ∀ v∈V, i y v∈(D v).S ∧ low (D v) (i y v)=y)
    {m : ℕ} (p : single n E.card^2*m<V.card) :
    ∃ W⊆V,m<W.card ∧ ∀ y∈E,∀ c≤1, Sync (depth n (F.h k)) c D (i y) W := by
  rw [pow_two,mul_assoc] at p
  obtain ⟨U,u,b,c⟩ := one a l h s (Nat.zero_le 1) p
  obtain ⟨W,w,d,e⟩ := one (V:=U) (i:=i) (E:=E) a l
    (fun v q => h v (u q)) (fun y j v q => s y j v (u q)) (le_refl 1) b
  refine ⟨W,w.trans u,d,?_⟩
  intro y t i f
  interval_cases i
  · exact GuardLinkFourPaths.restrict (c y t) w
  exact e y t
theorem saved (n m : ℕ) (p : 0<m) :
    single n m^2*(cap n+1)^(2*(m-1))=cost n^(2*m) := by
  change ((cap n+1)*per n^m)^2*_ = ((cap n+1)*per n)^(2*m)
  rw [mul_pow,mul_pow,mul_right_comm,←pow_add,←pow_mul,mul_comm m 2,
    show 2+2*(m-1)=2*m by omega]
#print axioms extract
#print axioms saved
end
end GuardLinkReuse
