-- Lean 4.30.0-rc2. One budget for earlier paid batches and all actual shared words.
import IslandPortRatioAbsoluteOrdered
namespace IslandPortRatioAbsoluteHit
open ForestGateFamily ForestPoolPairs ForestHiddenPrefix StripPoolSample StripPoolBlind
open StripNearTest StripPoolAfter GuardDualSlope IslandPortRatioPoolWord Finset Classical
open StripPoolPolicy IslandPortRatioFineJoint IslandPortRatioOrdered StripPoolVisit StripPoolDynamic
noncomputable section
variable {n k : ℕ} {f : ℕ → Sample n} {r : ℕ → ℕ → ℕ} {E W Z : Finset ℕ}
def Realized (f : ℕ → Sample n) (r : ℕ → ℕ → ℕ) (E : Finset ℕ) (x z : ℕ) :=
  ∃ i∈E,∃ l b,out (atRow (F f i) (r x i)) l b=z
def Before (E : Finset ℕ) (i : ℕ) := ∃ j∈E,i≤j
def Safe (f : ℕ → Sample n) (r : ℕ → ℕ → ℕ) (E W : Finset ℕ) :=
  ∀ x∈W,∀ j∈E,∀ l b,∀ t≤j,∀ z∈lot (f t),Strong n z (out (atRow (F f j) (r x j)) l b)
theorem apart (g : ∀ x∈W,RowsAt f x E (r x)) (s : Safe f r E W)
    {x z i v : ℕ} (X : x∈W) (d : Realized f r E x z)
    (b : Before E i) (m : v∈lot (f i)) : Strong n v z := by
  obtain ⟨a,A,l,c,rfl⟩ := d
  obtain ⟨j,J,h⟩ := b
  rw [(g x X).2 a A j J l c]
  exact s x X j J l c i h v m
theorem joint (a : 2^128≤n) (o : Ordered (count n) (fun _ => True) f)
    (e : E⊆range (count n)) (p : ∀ j∈E, real (F f j))
    (g : ∀ x∈W,RowsAt f x E (r x)) (s : Safe f r E W) (c : Complex f E W k)
    {U V D : Finset ℕ} (u : ∀ i∈U,Before E i) (v : V⊆W) (h : Narrow n D) {q : ℕ}
    (l : ∀ i∈U,∃ z∈lot (f i),Hits n D z q)
    (t : ∀ x∈V,∃ z,Realized f r E x z ∧ Hits n D z q) :
    U.card+V.card≤2 := by
  choose! z m H using l
  choose! w j G using t
  have a0 (i) (I : i∈U) : i<count n := by
    obtain ⟨b,B,d⟩ := u i I
    exact d.trans_lt (mem_range.mp (e B))
  have sh (x) (X : x∈V) : w x∈shell n := by
    obtain ⟨b,B,l,c0,d⟩ := j x X
    have h := p b B
    have y := h.1.2.2.2.2.2.2.2.1 (F f b).v h.2.2
    rw [←d]
    exact (ForestPoolAvoid.far a y h.2.1 (mem_erase.mp ((g x (v X)).1 b B).1).2 l c0).1
  let col := fun y => decide (4*y≤3*2^height n)
  have avoid {x y} (b : x∈shell n) (d : y∈shell n) (L : Hits n D x q) (T : Hits n D y q)
      (Q : Strong n x y) : col x≠col y := by
    obtain ⟨s,t,l,m,o,g,e⟩ := L
    obtain ⟨S,R,p,j,b0,q0,d0⟩ := T
    intro eq
    exact StripPoolScale.fixedOdds a Q b d m j o b0 (e.trans d0.symm)
      (by simpa only [col,decide_eq_true_eq] using (show col x=true ↔ col y=true by rw [eq]))
      (h _ g _ q0)
  have paid (i) (I : i∈U) := StripPoolSample.inside a (o.1 i (a0 i I)).1 (m i I)
  have mix (i) (I : i∈U) (x) (X : x∈V) : col (z i)≠col (w x) :=
    avoid (paid i I) (sh x X) (H i I) (G x X) (apart g s (v X) (j x X) (u i I) (m i I))
  let tag : ℕ ⊕ ℕ → Bool := Sum.elim (fun i => col (z i)) (fun x => col (w x))
  have inj : Set.InjOn tag (U.disjSum V : Set (ℕ ⊕ ℕ)) := by
    rintro (i|x) I (b|y) J eq <;> simp at I J
    · by_cases N : i=b
      · rw [N]
      exact (avoid (paid i I) (paid b J) (H i I) (H b J)
        (IslandPortRatioOrdered.rich o i (a0 i I) b (a0 b J) N _ (m i I) _ (m b J)) eq).elim
    · exact (mix i I y J eq).elim
    · exact (mix b J x I eq.symm).elim
    by_cases N : x=y
    · rw [N]
    apply False.elim
    apply avoid (sh x I) (sh y J) (G x I) (G y J) _ eq
    obtain ⟨b,B,l,r0,d⟩ := j x I
    obtain ⟨t,T,l0,r1,d0⟩ := j y J
    have M := (g x (v I)).1 b B
    have F0 := (g y (v J)).1 t T
    rw [←d,←d0]
    exact (c x (v I) y (v J) N b B t T _ M.1 _ F0.1 M.2.1 F0.2.1 l r0).1 l0 r1
  rw [←card_disjSum,←card_image_of_injOn inj]
  exact (card_le_univ _).trans (by simp)
#print axioms joint
end
end IslandPortRatioAbsoluteHit
