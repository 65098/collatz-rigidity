-- Lean 4.30.0-rc2. Uniform across real ordered batches, regardless of how the path was selected.
import StripPoolVisit
namespace StripPoolDynamic
open GuardDualFuture ForestGateFamily GuardDualTable StripPoolAfter StripPoolClock
open StripNearTest StripPreSpan FloorVisits CrossScale Clock24 Finset Classical
open StripPoolSample StripPoolPolicy IslandPortRatioOrdered StripPoolVisit StripPoolDepth
noncomputable section
variable {n t x z a : ℕ} {f : ℕ → Sample n} {V W : Finset ℕ}
def Hits (n : ℕ) (W : Finset ℕ) (z a : ℕ) :=
  ∃ x t l : ℕ, Landing (2^height n) x z t ∧ t≤M n ∧ 2^l*x∈W ∧ odds x t=a

theorem suffixHits {l i} (L : Landing (2^height n) x z t) (d : t≤M n)
    (u : i≤t) (w : 2^l*run x i∈W) : Hits n W z (odds (run x i) (t-i)) :=
  ⟨_,_,l,suffix L u,(Nat.sub_le ..).trans d,w,rfl⟩

theorem two (a0 : 2^128≤n) (o : Ordered (count n) (fun _ => True) f)
    (s : V⊆range (count n)) (h : Narrow n W)
    (g : ∀ i∈V,∃ z∈lot (f i),Hits n W z a) : V.card≤2 := by
  unfold Hits at g
  choose! z b x t l L p r e using g
  let tag := fun i => decide (4*z i≤3*2^height n)
  have inj : Set.InjOn tag ↑V := by
    intro i I j J eq
    by_contra ne
    have u := mem_range.mp (s I)
    have v := mem_range.mp (s J)
    have c := rich o i u j v ne _ (b i I) _ (b j J)
    have Z := StripPoolSample.inside a0 (o.1 i u).1 (b i I)
    have T := StripPoolSample.inside a0 (o.1 j v).1 (b j J)
    have col : (4*z i≤3*2^height n ↔ 4*z j≤3*2^height n) := by
      simpa only [tag,decide_eq_true_eq] using
        (show tag i=true ↔ tag j=true by rw [eq])
    exact StripPoolScale.fixedOdds a0 c Z T (L i I) (L j J) (p i I) (p j J)
      ((e i I).trans (e j J).symm) col (h _ (r i I) _ (r j J))
  rw [←card_image_of_injOn inj]
  exact (card_le_univ _).trans (by simp)

theorem levels (a0 : 2^128≤n) (Z : z∈shell n) (h : Narrow n W)
    (g : ∀ a∈V, Hits n W z a) : V.card≤183 := by
  unfold Hits at g
  choose! x t l L p r e using g
  have d (i) (I : i∈V) (j) (J : j∈V) (le : i≤j) (eq : i/band n=j/band n) : i=j := by
    have w : j-i<band n := by
      have m := Nat.mod_add_div i (band n)
      rw [eq] at m
      have := Nat.mod_add_div j (band n)
      have := Nat.mod_lt j (by unfold band;omega : 0<band n)
      omega
    rw [←e i I,←e j J] at le w ⊢
    exact (rigid a0 Z (L i I) (L j J) (p i I) (p j J) (h _ (r i I) _ (r j J)) le w).1
  apply le_trans _ (card_range 183).le
  apply card_le_card_of_injOn (fun i => i/band n)
  · intro i I
    apply mem_range.mpr
    apply (Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).mpr
    rw [←e i I]
    exact (ForestGateFiber.oddCount ..).trans_lt ((p i I).trans_lt (capacity a0))
  intro i I j J eq
  rcases le_total i j with b|b
  · exact d i I j J b eq
  exact (d j J i I b eq.symm).symm

theorem original (b : StripPoolUnion.Result n) (a0 : 2^128≤n) :
    ∃ f : ℕ → Sample n, Ordered (count n) (fun _ => True) f ∧
      ∀ V⊆range (count n),∀ W : Finset ℕ,Narrow n W →
      ∀ a, (∀ i∈V,∃ z∈lot (f i), Hits n W z a) → V.card≤2 := by
  obtain ⟨f,_,_,_,_,_,_,o,_⟩ := b
  exact ⟨f,o,fun _ s _ h _ g => two a0 o s h g⟩
#print axioms suffixHits
#print axioms two
#print axioms levels
#print axioms original
end
end StripPoolDynamic
