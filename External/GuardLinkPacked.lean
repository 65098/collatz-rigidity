-- Lean 4.30.0-rc2. Local packing with arbitrary cluster labels, plus real source ranks.
import GuardLinkSpacing
namespace GuardLinkPacked
open GuardLinkSpacing GuardLinkLocalBins
open GuardLinkRestart GuardLinkTwinKeys GuardLinkBuckets GuardLinkAdjacency
open GuardDualTable GuardLinkFan GuardLinkSuffix GuardLinkTotal GuardLinkPivot
open ForestGateFamily IslandPortRatioShift Finset Classical
noncomputable section
variable {n : ℕ} {F : Data n} {j r k : Fin (n+1)} {L R : Finset ℕ} {z v w : ℕ}

def cluster (n k : ℕ) (f : ℕ → ℕ) :=
  ∀ i j, f i=f j → (i+2)*width n (depth n k) ≤ j*width n (depth n k)+sep n k
theorem halves (n k t : ℕ) : cluster n k (fun i => (i+t)/2) := by
  intro i j e
  dsimp at e
  have q := Nat.mul_le_mul_right (width n (depth n k)) (show i+2≤j+3 by omega)
  rw [add_mul j] at q
  exact q.trans (Nat.add_le_add_left (wide n k) _)
theorem close {i j x y : ℕ} {k : ℕ} {f : ℕ → ℕ}
    (c : cluster n k f) (p : admits n (depth n k) x i) (q : admits n (depth n k) y j)
    (e : f i=f j) : x≤y+sep n k := by
  obtain ⟨w,l,_,rfl⟩ := p
  obtain ⟨v,_,r,rfl⟩ := q
  have h := c _ _ e
  have b := Nat.mod_add_div w (width n (depth n k))
  rw [mul_comm (width n (depth n k))] at b
  have := Nat.mod_lt w (show 0<width n (depth n k) by unfold width;positivity)
  rw [add_mul] at h
  have := Nat.div_mul_le_self v (width n (depth n k))
  omega
def fee (F : Data n) (r k : Fin (n+1)) (x : ℕ) (f : ℕ → ℕ) :=
  let I := window n (F.h r) (F.h k) x
  let A := left F r k ∩ I
  let B := right F r k ∩ I
  min ((meet A B).image f).card ((meet B A).image f).card
theorem le (F : Data n) (r k : Fin (n+1)) (x : ℕ) (f : ℕ → ℕ) :
    fee F r k x f≤GuardLinkBinCost.fee F r k x :=
  min_le_min card_image_le card_image_le
variable {V : Finset ℕ} {D : ℕ → Port n}
theorem pack (a : 2^128≤n) (l : F.h k<F.h r) (d : Ok F)
    (h : ∀ v∈V, Chosen F j r k L R z v (D v))
    {y : ℕ} (s : ∀ v∈V, ∃ x∈(D v).S, low (D v) x=y) (p : V.Nonempty) :
    ∃ w∈V, (∀ v∈V, src (D w)≤src (D v) ∧ src (D v)≤src (D w)+span n (F.h r) (F.h k)) ∧
      ∀ f, cluster n (F.h k) f → let I := window n (F.h r) (F.h k) (src (D w))
           let A := left F r k ∩ I
           let B' := right F r k ∩ I
           V.card≤min ((meet A B').image f).card ((meet B' A).image f).card := by
  obtain ⟨w,q,t⟩ := exists_min_image V (fun v => src (D v)) p
  refine ⟨w,q,?_,?_⟩
  · intro v m
    obtain ⟨x,r,e⟩ := s v m
    obtain ⟨o,u,f⟩ := s w q
    exact ⟨t v m,diameter a l (h v m) (h w q) r u (e.trans f.symm)⟩
  intro f c I A B'
  have inside (v) (m : v∈V) (i) (b : admits n (depth n (F.h k)) (src (D v)) i) : i∈I := by
    obtain ⟨x,r,e⟩ := s v m
    obtain ⟨o,u,f⟩ := s w q
    have H := diameter a l (h v m) (h w q) r u (e.trans f.symm)
    obtain ⟨c,g,j0,rfl⟩ := b
    exact mem_Icc.mpr ⟨Nat.div_le_div_right ((t v m).trans g),
      Nat.div_le_div_right (j0.trans (Nat.add_le_add_right H _))⟩
  have bound (A B : Finset ℕ)
      (g : ∀ v∈V, (∃ i∈A, admits n (depth n (F.h k)) (src (D v)) i) ∧
        (∃ i∈B, admits n (depth n (F.h k)) (src (D v)) i)) : V.card≤((meet A B).image f).card := by
    choose! I H using fun v p => (g v p).1
    apply card_le_card_of_injOn (fun v => f (I v))
    · intro v p
      obtain ⟨i,t,q⟩ := (g v p).2
      exact mem_image_of_mem f (mem_filter.mpr ⟨(H v p).1,i,t,neighbor (H v p).2 q,neighbor q (H v p).2⟩)
    intro v p w q e
    obtain ⟨C,K,M,T,_⟩ := GuardLinkSuffix.labels (h v p) (h v p).2.1
    obtain ⟨B,J,N,U,_⟩ := GuardLinkSuffix.labels (h w q) (h w q).2.1
    have s := (H v p).2
    have t := (H w q).2
    rw [←K] at c s
    rw [←K] at t
    have Z := forceWide (j:=(D v).b) (J:=(D w).b) a C B (by omega) (by omega)
      (K.trans J.symm) (T.trans U.symm) (close c s t e) (close c t s (Eq.symm e))
    exact (h v p).2.2.2.2.1.symm.trans (Z.trans (h w q).2.2.2.2.1)
  have both (v) (m : v∈V) :
      (∃ i∈A, admits n (depth n (F.h k)) (src (D v)) i) ∧
      (∃ i∈B', admits n (depth n (F.h k)) (src (D v)) i) := by
    obtain ⟨⟨i,r,e⟩,⟨o,u,f⟩⟩ := pair a l d (h v m)
    exact ⟨⟨i,mem_inter.mpr ⟨r,inside v m i e⟩,e⟩,o,mem_inter.mpr ⟨u,inside v m o f⟩,f⟩
  exact le_min (bound _ _ both) (bound _ _ (fun v p => (both v p).symm))
#print axioms pack
end
end GuardLinkPacked
