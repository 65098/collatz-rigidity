-- Lean 4.30.0-rc2. Localize compatible pre-landing bins to one repeated low.
import GuardLinkBuckets
import IslandPortRatioShift
namespace GuardLinkLocalBins
open GuardLinkRestart GuardLinkTwinKeys GuardLinkBuckets GuardLinkAdjacency
open GuardDualTable GuardLinkFan GuardLinkSuffix GuardLinkTotal GuardLinkPivot
open ForestGateFamily IslandPortRatioShift Finset Classical
noncomputable section
variable {n : ℕ} {F : Data n} {j r k : Fin (n+1)} {L R : Finset ℕ} {z v w : ℕ}
def span (n m k : ℕ) := B n k + 16*2^(m-height n)
theorem diameter (a : 2^128≤n) (l : F.h k<F.h r)
    {P Q : Port n} (g : Chosen F j r k L R z v P) (f : Chosen F j r k L R z w Q)
    {x y} (t : x∈P.S) (u : y∈Q.S) (e : low P x=low Q y) :
    src P≤src Q+span n (F.h r) (F.h k) := by
  have b : 5000≤n := by omega
  have E := upstream b l g f t u e
  have R0 := (exactLow b l g f t u E).mp e
  obtain ⟨A,_,M,_,T⟩ := labels g t
  obtain ⟨C,_,N,_,U⟩ := labels f u
  have H := (recoverEq b A C (M.trans N.symm) (T.trans U.symm)).mp (.inl E)
  have eq : IslandPortRatioDrift.src P x/B n (F.h k)=IslandPortRatioDrift.src Q y/B n (F.h k) := by
    rw [IslandPortRatioShift.split b l g t,IslandPortRatioShift.split b l f u,H,R0]
  have p := Nat.mod_add_div (IslandPortRatioDrift.src P x) (B n (F.h k))
  rw [eq] at p
  have q := Nat.mod_add_div (IslandPortRatioDrift.src Q y) (B n (F.h k))
  have := Nat.mod_lt (IslandPortRatioDrift.src P x) (show 0<B n (F.h k) from Nat.two_pow_pos _)
  have d := IslandPortRatioDrift.move a f g u t E.symm
  change IslandPortRatioDrift.src P P.i≤IslandPortRatioDrift.src Q Q.i+_
  unfold span
  omega
def window (n m k x : ℕ) :=
  Icc (x/width n (depth n k)) ((x+span n m k+width n (depth n k))/width n (depth n k))
variable {V : Finset ℕ} {D : ℕ → Port n}
theorem localize (a : 2^128≤n) (l : F.h k<F.h r) (d : Ok F)
    (h : ∀ v∈V, Chosen F j r k L R z v (D v))
    {y : ℕ} (s : ∀ v∈V, ∃ x∈(D v).S, low (D v) x=y) (p : V.Nonempty) :
    ∃ w∈V, let I := window n (F.h r) (F.h k) (src (D w))
           let A := left F r k ∩ I
           let B' := right F r k ∩ I
           V.card≤min (meet A B').card (meet B' A).card := by
  obtain ⟨w,q,t⟩ := exists_min_image V (fun v => src (D v)) p
  refine ⟨w,q,?_⟩
  intro I A B'
  have inside (v) (m : v∈V) (i) (b : admits n (depth n (F.h k)) (src (D v)) i) : i∈I := by
    obtain ⟨x,r,e⟩ := s v m
    obtain ⟨o,u,f⟩ := s w q
    have H := diameter a l (h v m) (h w q) r u (e.trans f.symm)
    obtain ⟨c,g,j0,rfl⟩ := b
    exact mem_Icc.mpr ⟨Nat.div_le_div_right ((t v m).trans g),
      Nat.div_le_div_right (j0.trans (Nat.add_le_add_right H _))⟩
  have bound (A B : Finset ℕ)
      (g : ∀ v∈V, (∃ i∈A, admits n (depth n (F.h k)) (src (D v)) i) ∧
        (∃ i∈B, admits n (depth n (F.h k)) (src (D v)) i)) : V.card≤(meet A B).card := by
    choose! I H using fun v p => (g v p).1
    apply card_le_card_of_injOn I
    · intro v p
      obtain ⟨i,t,q⟩ := (g v p).2
      exact mem_filter.mpr ⟨(H v p).1,i,t,neighbor (H v p).2 q,neighbor q (H v p).2⟩
    intro v p w q e
    obtain ⟨C,K,M,T,_⟩ := GuardLinkSuffix.labels (h v p) (h v p).2.1
    obtain ⟨B,J,N,U,_⟩ := GuardLinkSuffix.labels (h w q) (h w q).2.1
    have s := (H v p).2
    have t := (H w q).2
    rw [e,←K] at s
    rw [←K] at t
    have Z := force (j:=(D v).b) (J:=(D w).b) a C B (by omega) (by omega)
      (K.trans J.symm) (T.trans U.symm) (tight s t) (tight t s)
    exact (h v p).2.2.2.2.1.symm.trans (Z.trans (h w q).2.2.2.2.1)
  have both (v) (m : v∈V) :
      (∃ i∈A, admits n (depth n (F.h k)) (src (D v)) i) ∧
      (∃ i∈B', admits n (depth n (F.h k)) (src (D v)) i) := by
    obtain ⟨⟨i,r,e⟩,⟨o,u,f⟩⟩ := pair a l d (h v m)
    exact ⟨⟨i,mem_inter.mpr ⟨r,inside v m i e⟩,e⟩,o,mem_inter.mpr ⟨u,inside v m o f⟩,f⟩
  exact le_min (bound _ _ both) (bound _ _ (fun v p => (both v p).symm))
#print axioms localize
end
end GuardLinkLocalBins
