-- Lean 4.30.0-rc2. Delete only edges for which no whole prescribed
-- pattern is available. Old charged edges cannot be used to witness a new pattern.
import StripTriNetwork
namespace StripRectFilter
open StripTriRound StripTriClosed StripTriGraph StripGateCore
open Finset Classical
noncomputable section
abbrev Pattern := ℕ → ℕ → ℕ → Code → Edges → Prop
abbrev Record := ℕ → ℕ → ℕ → Code → Edges
variable {n : ℕ}
def forbid (n : ℕ) (R : Record) : ListAt := fun h k =>
  (Ioo k h).biUnion fun m => (codes n).biUnion fun c => R h m k c
variable (G : Family n) (P : Pattern) (R : Record)
def active (h m k : ℕ) (c : Code) := pool G (forbid n R) h m k c
def invariant :=
  ∀ h, ForestGateUniversal.InBlock h n → ∀ k, ForestGateUniversal.InBlock k n →
    ∀ m∈Ioo k h, ∀ c∈codes n,
      R h m k c ⊆ StripTriGraph.graph n h m k c ∧
      ∀ T⊆R h m k c ∪ active G R h m k c, P h m k c T → Disjoint T (R h m k c)

def covered (h m k : ℕ) (c : Code) (e : ℕ × ℕ) :=
  ∃ T⊆active G R h m k c, e∈T ∧ P h m k c T
def grow : Record := fun h m k c =>
  R h m k c ∪ (active G R h m k c).filter (fun e => ¬covered G P R h m k c e)

theorem init : invariant G P (fun _ _ _ _ => ∅) := by
  intro h _ k _ m _ c _
  exact ⟨empty_subset _,fun _ _ _ => disjoint_empty_right _⟩

theorem shrinks (h m k c) :
    active G (grow G P R) h m k c ⊆ active G R h m k c := by
  intro e s
  obtain ⟨v,S,D,p,b,t⟩ := mem_filter.mp s
  refine mem_filter.mpr ⟨v,S,D,p,?_,t⟩
  intro i r j l q z
  obtain ⟨a,d,x⟩ := mem_biUnion.mp z
  obtain ⟨w,u,f⟩ := mem_biUnion.mp x
  exact b i r j l q (mem_biUnion.mpr ⟨a,d,mem_biUnion.mpr ⟨w,u,mem_union_left _ f⟩⟩)

theorem advance (s : invariant G P R) : invariant G P (grow G P R) := by
  intro h p k q m u c v
  obtain ⟨a,b⟩ := s h p k q m u c v
  constructor
  · exact union_subset a ((filter_subset _ _).trans (filter_subset _ _))
  intro T f r
  have sub : T⊆R h m k c ∪ active G R h m k c := by
    apply f.trans
    exact union_subset (union_subset_union Subset.rfl (filter_subset _ _))
      ((shrinks G P R h m k c).trans subset_union_right)
  have d := b T sub r
  have t : T⊆active G R h m k c := fun _ x =>
    (mem_union.mp (sub x)).resolve_left (disjoint_left.mp d x)
  apply disjoint_left.mpr
  intro e z y
  rcases mem_union.mp y with l|l
  · exact disjoint_left.mp d z l
  exact (mem_filter.mp l).2 ⟨T,t,z,r⟩

theorem full (h k : ℕ) {m} (u : m∈Ioo k h) {c} (v : c∈codes n) {e}
    (f : e∈active G (grow G P R) h m k c) : covered G P R h m k c e := by
  by_contra t
  have w : e∈grow G P R h m k c :=
    mem_union_right _ (mem_filter.mpr ⟨shrinks G P R h m k c f,t⟩)
  have z : e∈forbid n (grow G P R) h k :=
    mem_biUnion.mpr ⟨m,u,mem_biUnion.mpr ⟨c,v,w⟩⟩
  obtain ⟨S,D,_,b,i,x,j,r,l,A,_,B,_,d⟩ := (mem_filter.mp f).2
  obtain ⟨y,g⟩ := mem_Ioo.mp u
  apply b i x j l (by omega)
  rwa [A,B,d]

theorem best : ∃ W, invariant G P W ∧
    ∀ h, ForestGateUniversal.InBlock h n → ∀ k, ForestGateUniversal.InBlock k n →
      ∀ m∈Ioo k h, ∀ c∈codes n, ∀ e∈active G W h m k c, covered G P W h m k c e := by
  let Q := fun l => ∃ W, invariant G P W ∧ score G (forbid n W)=l
  have ex : ∃ l, Q l := ⟨_,_,init G P,rfl⟩
  obtain ⟨W,b,g⟩ := Nat.find_spec ex
  refine ⟨W,b,?_⟩
  intro h p k q m r c t e w
  by_contra v
  have d : e∉active G (grow G P W) h m k c := fun s => v (full G P W h k r t s)
  have z := card_lt_card (show active G (grow G P W) h m k c ⊂ active G W h m k c from
    ⟨shrinks G P W h m k c,fun y => d (y w)⟩)
  have l : score G (forbid n W)≤score G (forbid n (grow G P W)) := by
    rw [g]
    exact Nat.find_min' ex ⟨_,advance G P W b,rfl⟩
  apply l.not_gt
  unfold score
  apply sum_lt_sum _ ⟨h,mem_Icc.mpr p,?_⟩
  · exact fun _ _ => sum_le_sum fun _ _ => sum_le_sum fun _ _ =>
      sum_le_sum fun _ _ => card_le_card (shrinks G P W _ _ _ _)
  apply sum_lt_sum _ ⟨k,mem_Icc.mpr q,?_⟩
  · exact fun _ _ => sum_le_sum fun _ _ => sum_le_sum fun _ _ => card_le_card (shrinks G P W _ _ _ _)
  apply sum_lt_sum _ ⟨m,r,?_⟩
  · exact fun _ _ => sum_le_sum fun _ _ => card_le_card (shrinks G P W _ _ _ _)
  exact sum_lt_sum (fun _ _ => card_le_card (shrinks G P W _ _ _ _)) ⟨c,t,z⟩

#print axioms advance
#print axioms full
#print axioms best
end
end StripRectFilter
