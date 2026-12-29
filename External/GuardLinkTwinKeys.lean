-- Lean 4.30.0-rc2. Two independent finite upper bounds on each low-value fiber.
import GuardLinkTernary
namespace GuardLinkTwinKeys
open GuardLinkTernary GuardLinkRestart GuardDualTable GuardLinkFan GuardLinkSuffix
open StripTriStamp StripTriGraph CrossScale Clock24 IslandRestart Finset Classical
noncomputable section
variable {n : ℕ} {F : Data n} {j r k : Fin (n+1)} {L R : Finset ℕ} {z v : ℕ}
def keys (y m s d : ℕ) := ((range (m+1)) ×ˢ (range (2^m))).filter fun p =>
  valid y m s d p.1 p.2 ∧ 2^p.1 < 2*(3^(s-odds p.2 (m-p.1))*2^d)
theorem member {x m t y s d : ℕ} (u : t≤m) (r : run x m=y) (o : odds x m=s)
    (h : First d x t) : (t,key x m t)∈keys y m s d := by
  have a := certify u r o h.1
  refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (by omega),
    mem_range.mpr (a.1.trans_le (Nat.pow_le_pow_right (by decide) (Nat.sub_le ..)))⟩,a,?_⟩
  dsimp only
  have b := ChargeLanding.splitOdds x t (m-t)
  have c := (DeepFork.shadow (key x m t) (run x t/2^(m-t)) (m-t)).1
  unfold key at *
  rw [Nat.mod_add_div] at c
  rw [Nat.add_sub_of_le u,o,c] at b
  rw [show s-odds (run x t%2^(m-t)) (m-t)=odds x t by omega]
  cases t with
  | zero => simp only [pow_zero]; have := Nat.two_pow_pos d; simp [odds];omega
  | succ t =>
    have p := h.2 t (by omega)
    unfold Hit at p
    rw [pow_succ']
    exact Nat.mul_lt_mul_of_pos_left (lt_of_lt_of_le (lt_of_not_ge p)
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<3)
        (show odds x t≤odds x (t+1) by rw [odds];omega)))) (by decide)
def src (P : Port n) := X (P.D P.i) P.b
variable {V : Finset ℕ} {D : ℕ → Port n}
theorem count (a : 2^128≤n) (l : F.h k<F.h r)
    (h : ∀ v∈V, Chosen F j r k L R z v (D v)) (c m y s : ℕ)
    (data : ∀ v∈V, run (src (D v)+c) m=y ∧ odds (src (D v)+c) m=s ∧
      Hit (depth n (F.h k)) (src (D v)+c) m ∧ m≤cap n) :
    V.card≤(keys y m s (depth n (F.h k))).card := by
  choose! T H using (fun v p => existsFirst (data v p).2.2.1)
  apply card_le_card_of_injOn (fun v => (T v,key (src (D v)+c) m (T v)))
  · intro v p
    exact member (H v p).1 (data v p).1 (data v p).2.1 (H v p).2
  intro v p w q e
  obtain ⟨C,K,M,Tag1,_⟩ := labels (h v p) (h v p).2.1
  obtain ⟨B,J,N,Tag2,_⟩ := labels (h w q) (h w q).2.1
  obtain ⟨t,f⟩ := Prod.mk.inj e
  rw [←t] at f
  have U := (H v p).2.2
  have W := (H w q).2.2
  rw [←K] at U W
  rw [←t] at W
  have E := GuardLinkTernary.read (j:=(D v).b) (J:=(D w).b) (c:=c) a C B
    (by omega) (by omega) (K.trans J.symm) (Tag1.trans Tag2.symm) (H v p).1
    (data v p).2.2.2 ((data v p).1.trans (data w q).1.symm)
    ((data v p).2.1.trans (data w q).2.1.symm) U W f
  exact (h v p).2.2.2.2.1.symm.trans (E.trans (h w q).2.2.2.2.1)
theorem twin (a : 2^128≤n) (l : F.h k<F.h r) (d : Ok F)
    (h : ∀ v∈V, Chosen F j r k L R z v (D v)) :
    V.card≤min (keys (F.z r) (F.m r) (o F r) (depth n (F.h k))).card
      (keys (F.v r) (F.t r) (GuardDualTable.p F r) (depth n (F.h k))).card := by
  apply le_min
  · apply count a l h 0
    intro v p
    obtain ⟨A,K,M,_,T⟩ := labels (h v p) (h v p).2.1
    have H := (h v p).2.2.1.2.2.2.2.1
    have Z := determine (by omega) A d M T (congrArg Prod.snd H)
    have i : ((D v).D (D v).i).m (D v).b=F.m r := congrArg (fun x : Tag => x.1.1.1) T
    have e : o ((D v).D (D v).i) (D v).b=o F r := congrArg (fun x : Tag => x.1.1.2) T
    rw [←i,←K,Nat.add_zero]
    exact ⟨(A.2 _).2.2.1.1.trans Z.1,e,(reaches (k:=(D v).c) (j:=(D v).b) A (by omega)).1,
      (A.2 _).2.2.2.2.1.trans (Nat.mul_le_mul_left _ (A.2 _).1.2)⟩
  apply count a l h 1
  intro v p
  obtain ⟨A,K,M,_,T⟩ := labels (h v p) (h v p).2.1
  have H := (h v p).2.2.1.2.2.2.2.1
  have Z := determine (by omega) A d M T (congrArg Prod.snd H)
  have i : ((D v).D (D v).i).t (D v).b=F.t r := congrArg (fun x : Tag => x.1.2.1) T
  have e : GuardDualTable.p ((D v).D (D v).i) (D v).b=GuardDualTable.p F r :=
    congrArg (fun x : Tag => x.1.2.2) T
  rw [←i,←K]
  exact ⟨(A.2 _).2.2.2.1.1.trans Z.2,e,(reaches (k:=(D v).c) (j:=(D v).b) A (by omega)).2,
    (A.2 _).2.2.2.2.2.1.trans (Nat.mul_le_mul_left _ (A.2 _).1.2)⟩
#print axioms twin
end
end GuardLinkTwinKeys
