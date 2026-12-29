-- Lean 4.30.0-rc2. Exclude arbitrary column lists, then compare entire populations.
import StripRichJoint
namespace StripRichColumns
open GuardLinkScale GuardDualTable GuardDualSlope ForestGateFamily GuardLinkRect
open StripRichClosed StripFuzzyRows StripFuzzyExtra StripRichJoint Finset Classical
noncomputable section
variable {n : ℕ} {D E : ℕ → Data n} {S T : Finset ℕ} {i m : ℕ}

theorem spread {F : Data n} (g : Ok F) (V : Finset (Col n)) (h : V.card+14≤n) :
    ∃ j∉V, ∃ k∉V, F.h k+14≤F.h j := by
  let W := univ \ V
  have w : 14<W.card := by
    rw [show W=univ \ V from rfl,card_sdiff_of_subset (subset_univ V),card_univ,Fintype.card_fin]
    omega
  have l := card_pos.mp (show 0<W.card by omega)
  obtain ⟨k,p,t⟩ := exists_min_image W F.h l
  have y : ¬W.image F.h ⊆ Ico (F.h k) (F.h k+14) := by
    intro b
    have := card_le_card b
    rw [card_image_of_injective _ g.1,Nat.card_Ico] at this;omega
  obtain ⟨x,e,q⟩ := not_subset.mp y
  obtain ⟨j,f,rfl⟩ := mem_image.mp e
  exact ⟨j,(mem_sdiff.mp f).2,k,(mem_sdiff.mp p).2,
    le_of_not_gt (fun c => q (mem_Ico.mpr ⟨t j f,c⟩))⟩

def Grid (S : Finset ℕ) (D : ℕ → Data n) (i : ℕ) (r : Col n)
    (T : Finset ℕ) (E : ℕ → Data n) (m : ℕ) (s : Col n) (b : Bool) (j k : Col n) :=
  let L := (mates S D i r b).image fun x => (D x).z j
  let R := (mates T E m s b).image fun y => (E y).v k
  mass n≤L.card ∧ mass n≤R.card ∧
    (D i).z j∉L ∧ (E m).v k∉R ∧ ∀ z∈L,∀ t∈R, Protected n z t

theorem extraPair (a : 2^128≤n) (g : Closed S D) (h : Closed T E) (u : i∈S) (v : m∈T)
    {r s : Col n} {b : Bool} (link : out (D i) r b=out (E m) s b)
    (V W : Finset (Col n)) (l : V.card+14≤n) (p : W.card+14≤n) :
    ∃ j∉V,∃ k∉W, (Offset ⟨r,s,b⟩ j k 14 (D i) (E m) ∧ Grid S D i r T E m s b j k) ∨
        (Offset ⟨s,r,b⟩ k j 14 (E m) (D i) ∧ Grid T E m s S D i r b k j) := by
  obtain ⟨j,f,J,o,y⟩ := spread (data g.1.1 u) V l
  obtain ⟨k,c,K,t,x⟩ := spread (data h.1.1 v) W p
  by_cases d : Offset ⟨r,s,b⟩ j K 14 (D i) (E m)
  · exact ⟨j,f,K,t,Or.inl ⟨d,StripRichJoint.product a g h u v link d⟩⟩
  have z : Offset ⟨s,r,b⟩ k J 14 (E m) (D i) := by
    simp only [Offset] at d ⊢;omega
  exact ⟨J,o,k,c,Or.inr ⟨z,StripRichJoint.product a h g v u link.symm z⟩⟩

theorem spare (a : 2^128≤n) (j r k : Col n) : (insert j (insert r {k}) : Finset (Col n)).card+14≤n := by
  have u := card_insert_le j (insert r {k} : Finset (Col n))
  have v := card_insert_le r ({k} : Finset (Col n))
  rw [card_singleton] at v;omega

theorem anchors {F : Data n} {j r k : Col n} {L R : Finset ℕ} (a : 2^128≤n) (d : Ok F)
    (w : StripRichRect.Box F j r k L R) {z v} (l : z∈L) (p : v∈R) :
    ∃ (U : Finset ℕ) (H : ℕ → Data n), Closed U H ∧ ∃ y∈U,∃ J M K,
      (H y).h J=F.h j ∧ (H y).h M=F.h r ∧ (H y).h K=F.h k ∧
      (H y).z M=F.z r ∧ (H y).v M=F.v r ∧ (H y).z J=z ∧ (H y).v K=v ∧
      StripRichRect.Box (H y) J M K L R := by
  obtain ⟨U,H,g,y,t,J,M,K,e,f,b,c,x,q,w0⟩ := StripRichRect.sameCells w l p
  have r0 := StripTriGraph.middle (by omega : 5000≤n) (data g.1.1 t) d f c
  exact ⟨U,H,g,y,t,J,M,K,e,f,b,r0.1,r0.2,x,q,w0⟩
#print axioms spread
#print axioms extraPair
#print axioms spare
#print axioms anchors
end
end StripRichColumns
