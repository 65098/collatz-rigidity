-- Lean 4.30.0-rc2. Only six transitive orderings of the three increments.
import GuardLinkWordTight
namespace GuardLinkSix
open Finset Classical
noncomputable section
variable {S : Finset ℕ}
theorem chain {α : Type} [Fintype α] (R : α → ℕ → ℕ → Prop)
    (step : ∀ c x y z, R c x y → R c y z → R c x z)
    (cover : ∀ x y, x<y → ∃ c, R c x y)
    {r : ℕ} (h : r^Fintype.card α<S.card) :
    ∃ c, ∃ W⊆S,r<W.card ∧ ∀ x∈W,∀ y∈W,x<y → R c x y := by
  by_contra! e
  let good := fun c x => S.powerset.filter fun W : Finset ℕ =>
    x∈W ∧ (∀ y∈W,y≤x) ∧ ∀ i∈W,∀ j∈W,i<j → R c i j
  have ex (c) (x) (t : x∈S) : (good c x).Nonempty := by
    exact ⟨{x},mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr t),
      mem_singleton_self _,by simp,by simp⟩⟩
  choose! W u M using fun c x t => exists_max_image (good c x) card (ex c x t)
  have inc (c) (x) (t : x∈S) (y) (s : y∈S) (z : x<y) (l : R c x y) :
      (W c x).card<(W c y).card := by
    obtain ⟨g,v,b,o⟩ := mem_filter.mp (u c x t)
    have r0 : insert y (W c x)∈good c y := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset s (mem_powerset.mp g)),
        mem_insert_self ..,?_,?_⟩
      · intro i q
        rcases mem_insert.mp q with rfl|q
        · exact le_rfl
        exact (b i q).trans z.le
      intro i qi j vj a
      rcases mem_insert.mp qi with rfl|q <;> rcases mem_insert.mp vj with rfl|w
      · omega
      · have := b j w;omega
      · rcases (b i q).eq_or_lt with rfl|m
        · exact l
        exact step c i x _ (o i q x v m) l
      exact o i q j w a
    have H := M c y s _ r0
    rw [card_insert_of_notMem (fun m => z.not_ge (b y m))] at H
    exact H
  have size (x) (p : x∈S) (c) : (W c x).card≤r := by
    obtain ⟨b,_,_,o⟩ := mem_filter.mp (u c x p)
    by_contra! f
    obtain ⟨i,q,j,t,v,g⟩ := e c _ (mem_powerset.mp b) f
    exact g (o i q j t v)
  let tag : ↥S → α → Fin r := fun x c =>
    ⟨(W c x).card-1,by
      have := size x x.2 c
      have := card_pos.mpr (show (W c x).Nonempty from ⟨x,(mem_filter.mp (u c x x.2)).2.1⟩)
      omega⟩
  have strict (x y : ↥S) (z : x.val<y.val) (a : tag x=tag y) : False := by
    obtain ⟨c,l⟩ := cover x y z
    have := inc c x x.2 y y.2 z l
    have := card_pos.mpr (show (W c x).Nonempty from ⟨x,(mem_filter.mp (u c x x.2)).2.1⟩)
    have q := congrArg Fin.val (congrFun a c)
    dsimp only [tag] at q
    omega
  have inj : Function.Injective tag := by
    intro x y g
    rcases lt_trichotomy x.val y.val with z|z|z
    · exact (strict x y z g).elim
    · exact Subtype.ext z
    exact (strict y x z g.symm).elim
  exact h.not_ge (by simpa using Fintype.card_le_of_injective tag inj)

def order (x y z : ℕ) : Fin 6 → ℕ × ℕ × ℕ :=
  ![(x,y,z),(x,z,y),(y,x,z),(y,z,x),(z,x,y),(z,y,x)]
def sorted (f : ℕ → ℕ → ℤ) (a b c x y : ℕ) :=
  f a y-f a x ≤ f b y-f b x ∧ f b y-f b x ≤ f c y-f c x
theorem triple (f : ℕ → ℕ → ℤ) (a b c : ℕ) {r : ℕ} (h : r^6<S.card) :
    ∃ t : Fin 6, ∃ W⊆S,r<W.card ∧ ∀ x∈W,∀ y∈W,x<y →
      let p := order a b c t
      sorted f p.1 p.2.1 p.2.2 x y := by
  apply chain (fun t x y => let p := order a b c t;sorted f p.1 p.2.1 p.2.2 x y)
  · intro t x y z
    dsimp [sorted]
    omega
  · intro x y _
    by_cases A : f a y-f a x≤f b y-f b x
    · by_cases B : f b y-f b x≤f c y-f c x
      · exact ⟨0,A,B⟩
      by_cases C : f a y-f a x≤f c y-f c x
      · exact ⟨1,C,le_of_not_ge B⟩
      exact ⟨4,le_of_not_ge C,A⟩
    by_cases B : f a y-f a x≤f c y-f c x
    · exact ⟨2,le_of_not_ge A,B⟩
    by_cases C : f b y-f b x≤f c y-f c x
    · exact ⟨3,C,le_of_not_ge B⟩
    exact ⟨5,le_of_not_ge C,le_of_not_ge A⟩
  simpa using h
#print axioms triple
end
end GuardLinkSix
