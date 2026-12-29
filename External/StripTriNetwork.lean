-- Lean 4.30.0-rc2. Requires the merged cache through ForestLateTriple.
-- Every replacement edge occurs on another table of the SAME surviving family.
import StripTriClosed
import ForestLateTriple
namespace StripTriNetwork
open StripTriGraph StripTriCost StripTriRound StripTriClosed StripGateClock
open ForestGateFamily ForestLateTable GuardDualTable ForestTriUnique
open GateTest Finset Classical Filter
noncomputable section
variable {n : ℕ} {S : Finset ℕ} {D : ℕ → Data n}

def strong (n : ℕ) : Family n := fun S D =>
  Kept S D ∧ (∀ i∈S, GuardDualLift.Long (D i) ∧ ForestLateTriple.Linked (D i)) ∧
    2^(97*height n/100)≤S.card
def live (S : Finset ℕ) (D : ℕ → Data n) :=
  strong n S D ∧ passes (book strong n) S D
def reject (h : ℕ) := StripGateAvoid.loss drop h ∪ StripGateAvoid.loss (book strong) h

theorem paid : Summable (scaled reject) := by
  apply Summable.of_nonneg_of_le (fun _ => by unfold scaled; positivity) _
    ((StripGateAvoid.paid safe).add (StripGateAvoid.paid (available strong)))
  intro h
  unfold scaled
  rw [← add_div,← add_div,← Nat.cast_add]
  exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (card_union_le _ _)) (by positivity)) (by positivity)

theorem clear (a : 5000≤n) (g : Kept S D) {i} (u : i∈S) {j k} (l : (D i).h k<(D i).h j)
    (b : X (D i) j∉reject ((D i).h j)) :
    ((D i).z j,(D i).v k)∉book strong n ((D i).h j) ((D i).h k) := by
  intro e
  have d := ok (source g u)
  obtain ⟨p,s,f,_⟩ := d.2 j
  obtain ⟨q,t,_,z,_⟩ := d.2 k
  have y : prefixAt (X (D i) j) ((D i).h k)=X (D i) k :=
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (Nat.succ_le_succ l.le))
  apply b
  apply mem_union_right
  have w : ∃ r, 5000 ≤ r ∧ ForestGateUniversal.InBlock ((D i).h j) r := ⟨n,a,p⟩
  rw [StripGateAvoid.loss,dif_pos w,ForestGateUniversal.unique w.choose_spec.2 p]
  exact mem_biUnion.mpr ⟨_,Finset.mem_filter.mpr ⟨mem_range.mpr l,q⟩,
    Finset.mem_filter.mpr ⟨s,_,_,e,s,by rw [y];exact t,_,_,f,by rw [y];exact z⟩⟩

theorem forced (bad : ∃ x,0<x ∧ ¬Converges x) :
    ∃ᶠ n in atTop, ∃ (S : Finset ℕ) (D : ℕ → Data n), live S D := by
  apply ((ForestLateSelect.forced reject paid bad).and_eventually
    (eventually_ge_atTop (2^128))).mono
  rintro n ⟨⟨S,D,g,f,v⟩,a⟩
  refine ⟨S,D,⟨g,fun i u => ⟨(f i u).1,ForestLateTriple.link a g u
    (fun j b => (f i u).2 j (mem_union_left _ b))⟩,ForestLateSize.rows a v⟩,?_⟩
  exact fun i t j k l => clear (by omega) g t l ((f i t).2 j)

def slice (F : Data n) (j r k : Fin (n+1)) :=
  pool (strong n) (book strong n) (F.h j) (F.h r) (F.h k) (code F j r k)

theorem member (g : live S D) {i} (u : i∈S) (j r k) :
    ((D i).z j,(D i).v k)∈slice (D i) j r k := by
  have z := g.1.1
  have p := ((ok (source z u)).2 j).2.2.1
  have q := ((ok (source z u)).2 k).2.2.2.1
  exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem_product.mpr
    ⟨mem_range.mpr (Nat.lt_succ_of_le p.2.1),mem_range.mpr (Nat.lt_succ_of_le q.2.1)⟩,
    actual z u j r k⟩,S,D,g.1,g.2,i,u,j,r,k,rfl,rfl,rfl,rfl,rfl⟩

theorem stable (a : 5000≤n) (g : live S D) {i} (u : i∈S) {j r k}
    (t : (D i).h k<(D i).h r) (v : (D i).h r<(D i).h j) :
    StripTriPeel.bi (lim n ((D i).h j) ((D i).h j-(D i).h r))
      (lim n ((D i).h j) ((D i).h r-(D i).h k)) (slice (D i) j r k) := by
  have z := ok (source g.1.1 u)
  exact complete strong n _ (z.2 j).1 _ (z.2 k).1 _ (mem_Ioo.mpr ⟨t,v⟩)
    _ (belongs a z j r k)

theorem again {F : Data n} {j r k} {e} (p : e∈slice F j r k) :
    ∃ (W : Finset ℕ) (E : ℕ → Data n), live W E ∧ Inside W E (F.h j) (F.h r) (F.h k) (code F j r k) e := by
  obtain ⟨W,E,t,s,v⟩ := (Finset.mem_filter.mp p).2
  exact ⟨W,E,⟨t,s⟩,v⟩

#print axioms paid
#print axioms forced
#print axioms member
#print axioms stable
#print axioms again
end
end StripTriNetwork
