-- Lean 4.30.0-rc2. Any pattern forced inside a nonempty min-degree
-- subgraph can be demanded through EVERY selected edge, recursively.
import StripRectFilter
namespace StripRectPrice
open StripTriGraph StripTriPeel StripTriCost StripTriRound StripRectFilter
open StripTriNetwork StripTriReserve StripGateCore ForestGateUniversal
open ForestLateTable ForestGateFamily GuardDualTable GateTest Finset Classical
noncomputable section
variable {n : ℕ}

def sufficient (n : ℕ) (P : Pattern) :=
  ∀ h, InBlock h n → ∀ k, InBlock k n → ∀ m∈Ioo k h, ∀ c∈codes n,
  ∀ T⊆StripTriGraph.graph n h m k c, T.Nonempty →
    bi (lim n h (h-m)) (lim n h (m-k)) T →
      ∃ U⊆T, U.Nonempty ∧ P h m k c U

def G (n : ℕ) : Family n := fun S D => live S D
def history (P : ∀ _ : ℕ, Pattern) (n : ℕ) := Classical.choose (best (G n) (P n))
def avoid (P : ∀ _ : ℕ, Pattern) (n : ℕ) := forbid n (history P n)
variable (P : ∀ _ : ℕ, Pattern)
theorem available (b : ∀ n, 5000≤n → sufficient n (P n)) :
    StripGateAvoid.admissible (avoid P) := by
  intro n a h p k q _
  have t := (Classical.choose_spec (best (G n) (P n))).1
  apply le_trans _ (StripTriReserve.bound (k:=k) a (by have := p.1;omega : 0<h))
  apply Nat.mul_le_mul_right
  apply card_biUnion_le.trans
  apply sum_le_sum
  intro m u
  apply card_biUnion_le.trans
  apply sum_le_sum
  intro c v
  obtain ⟨w,d⟩ := t h p k q m u c v
  obtain ⟨T,e,f,g⟩ := StripTriPeel.peel (lim n h (h-m)) (lim n h (m-k)) (history P n h m k c)
  have empty : T=∅ := by
    by_contra z
    obtain ⟨U,l,⟨x,r⟩,s⟩ := b n a h p k q m u c v T (e.trans w) (nonempty_iff_ne_empty.mpr z) f
    exact disjoint_left.mp (d U ((l.trans e).trans subset_union_left) s) r (e (l r))
  rw [empty,sdiff_empty] at g
  exact g.trans (StripTriReserve.mono w)

def kept (S : Finset ℕ) (D : ℕ → Data n) := live S D ∧ passes (avoid P n) S D
def erase (h : ℕ) := reject h ∪ StripGateAvoid.loss (avoid P) h

theorem paid (b : ∀ n, 5000≤n → sufficient n (P n)) :
    Summable (StripGateClock.scaled (erase P)) := by
  apply Summable.of_nonneg_of_le (fun _ => by unfold StripGateClock.scaled; positivity) _
    (StripTriNetwork.paid.add (StripGateAvoid.paid (available P b)))
  intro h
  unfold StripGateClock.scaled
  rw [← add_div,← add_div,← Nat.cast_add]
  exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (card_union_le _ _)) (by positivity)) (by positivity)

theorem forced (b : ∀ n, 5000≤n → sufficient n (P n)) (bad : ∃ x,0<x ∧ ¬Converges x) :
    ∃ᶠ n in Filter.atTop, ∃ (S : Finset ℕ) (D : ℕ → Data n), kept P S D := by
  apply ((ForestLateSelect.forced _ (paid P b) bad).and_eventually
    (Filter.eventually_ge_atTop (2^128))).mono
  rintro n ⟨⟨S,D,g,f,v⟩,a⟩
  have m (i) (u : i∈S) (j) : X (D i) j ∉ reject ((D i).h j) :=
    fun z => (f i u).2 j (mem_union_left _ z)
  refine ⟨S,D,⟨⟨g,fun i u => ⟨(f i u).1,ForestLateTriple.link a g u
    (fun j z => m i u j (mem_union_left _ z))⟩,ForestLateSize.rows a v⟩,
    fun i u j k l => clear (by omega) g u l (m i u j)⟩,?_⟩
  intro i u j k l e
  have d := ok (source g u)
  obtain ⟨p,s,t,_⟩ := d.2 j
  obtain ⟨q,r,_,z,_⟩ := d.2 k
  have y : prefixAt (X (D i) j) ((D i).h k)=X (D i) k :=
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (Nat.succ_le_succ l.le))
  apply (f i u).2 j
  apply mem_union_right
  have w : ∃ r, 5000 ≤ r ∧ InBlock ((D i).h j) r := ⟨n,by omega,p⟩
  rw [StripGateAvoid.loss,dif_pos w,ForestGateUniversal.unique w.choose_spec.2 p]
  exact mem_biUnion.mpr ⟨_,mem_filter.mpr ⟨mem_range.mpr l,q⟩,
    mem_filter.mpr ⟨s,_,_,e,s,by rw [y];exact r,_,_,t,by rw [y];exact z⟩⟩

theorem through {S : Finset ℕ} {D : ℕ → Data n} (a : 5000≤n) (g : kept P S D)
    {i} (u : i∈S) {j r k} (t : (D i).h k<(D i).h r) (v : (D i).h r<(D i).h j) :
    let F := D i
    ∃ T⊆active (G n) (history P n) (F.h j) (F.h r) (F.h k) (code F j r k),
      (F.z j,F.v k)∈T ∧ P n (F.h j) (F.h r) (F.h k) (code F j r k) T := by
  have z := ok (source g.1.1.1 u)
  exact (Classical.choose_spec (best (G n) (P n))).2 _ (z.2 j).1 _ (z.2 k).1 _
    (mem_Ioo.mpr ⟨t,v⟩) _ (belongs a z j r k) _
    (mem_filter.mpr ⟨(mem_filter.mp (member g.1 u j r k)).1,S,D,g.1,g.2,
      i,u,j,r,k,rfl,rfl,rfl,rfl,rfl⟩)
#print axioms available
#print axioms forced
#print axioms through
end
end StripRectPrice
