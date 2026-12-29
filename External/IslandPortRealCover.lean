-- Lean 4.30.0-rc2. Compile asynchronous hits of a shared target family into ForestMenuExtract.Covers.
import IslandPortRealMenu
import ForestMenuExtract
namespace IslandPortRealCover
open IslandPortRealMenu IslandPortMenuFee IslandPortMultiAnchor StripAnchor
open ForestMenuLocal ForestMenuEnergy ForestMenuBlocks ForestMenuExtract Classical CrossScale
noncomputable section

abbrev Plan := ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Finset ℕ
def sizeOK (D : Plan) := ∀ j w d c B r, (D j w d c B r).card≤M w
def labels (_j w d : ℕ) := Finset.range (2^(bits w*d))
def book (D : Plan) (j w d c : ℕ) : Table := fun B u r =>
  if 384≤u ∧ w=u then menu u (D j u d c B r) else ∅

theorem fits {D : Plan} (p : sizeOK D) : FitsBook labels (book D) := by
  intro j w d
  refine ⟨(Finset.card_range _).le,fun c _ B u r => ?_⟩
  unfold book
  split
  · rename_i a
    exact card a.1 (p _ _ _ _ _ _)
  simp

def output (w k y : ℕ) := run (y%2^(k+1)) (k+1+w)
def meets (D : Plan) (j w d c k y : ℕ) :=
  ∃ n<M w, Safe (M w) (output w k y) n ∧
    run (output w k y) n ∈ D j w d c (k+1-w) (y%2^(k+1-w))

theorem encode {D : Plan} {j w d c k y : ℕ} (u : 384≤w) (v : meets D j w d c k y) :
    hit (book D j w d c) w (k+1) y := by
  obtain ⟨n,l,a,b⟩ := v
  unfold hit book
  rw [if_pos ⟨u,rfl⟩]
  exact mem l a b

variable (K : ℕ → ℕ → ℕ → ℕ) (A : ℕ → ℕ) (D : Plan)
def RealCover (y H : ℕ) (V : Finset ℕ) :=
  V ⊆ StripHarmonic.prior (S K A labels (book D)) H y ∧
  ∀ m : ℕ, 3≤m → (V ∩ Finset.Ico (edge m) (edge (m+1))).Nonempty →
    ∃ j c, j∈block (S K A labels (book D)) m y H ∧
      (∀ k∈block (S K A labels (book D)) m y H, k≤j) ∧
      c∈labels j (W m) (m+1) ∧ ∀ k∈V ∩ Finset.Ico (edge m) (edge (m+1)), k≠j →
        meets D j (W m) (m+1) c k y

theorem convert {y H : ℕ} {V : Finset ℕ} (p : RealCover K A D y H V) :
    Covers K A labels (book D) y H V := by
  refine ⟨p.1,fun m a n => ?_⟩
  obtain ⟨j,c,h,b,u,f⟩ := p.2 m a n
  have l : 384≤W m := (by decide : 384≤2^9).trans
    (Nat.pow_le_pow_right (by decide : 0<2) (by omega : 9≤5*m))
  exact ⟨j,c,h,b,u,fun k e z => encode l (f k e z)⟩

theorem uniform : ∃ L : ℝ, ∀ y H V, RealCover K A D y H V → ∑ k∈V, weight y k ≤ L := by
  obtain ⟨L,l⟩ := ForestMenuExtract.uniform K A labels (book D)
  exact ⟨L,fun y H V q => l y H V (convert K A D q)⟩

def segment (a : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Plan :=
  fun j w d c B r => (Finset.range (M w)).image (run (a j w d c B r))
theorem segmentOK (a) : sizeOK (segment a) :=
  fun _ _ _ _ _ _ => Finset.card_image_le.trans (Finset.card_range _).le
theorem share {a : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} {j w d c k y n t : ℕ}
    (l : n<M w) (r : t<M w) (g : Safe (M w) (output w k y) n)
    (e : run (output w k y) n=run (a j w d c (k+1-w) (y%2^(k+1-w))) t) :
    meets (segment a) j w d c k y :=
  ⟨n,l,g,Finset.mem_image.mpr ⟨t,Finset.mem_range.mpr r,e.symm⟩⟩
#print axioms fits
#print axioms uniform
#print axioms share
end
end IslandPortRealCover
