import RapidLimit
namespace RapidWeights
open Finset Classical CrossScale FloorVisits RapidShort RapidSites TimedClock GridVisit
noncomputable section
variable {M H x z y : ℕ}

def cell (M H z : ℕ) := (Ico M (2*M)).filter fun x =>
  ∃ t, t+bits M/400 ≤ limit M ∧ Landing H x z t
def targets (H : ℕ) := Icc ((H+1)/2) H
def pool (M H : ℕ) (Z : Finset ℕ) := Z.biUnion (cell M H)
def resistant (M H J : ℕ) := (targets H).filter fun z => ¬visits 32 (bits M/400+J) z
def load (M H J : ℕ) := ∑ z ∈ resistant M H J, (cell M H z).card

theorem unique (h : x ∈ cell M H z) (g : x ∈ cell M H y) : z=y := by
  obtain ⟨_,t,_,a⟩ := mem_filter.mp h
  obtain ⟨_,u,_,b⟩ := mem_filter.mp g
  rcases lt_trichotomy t u with p|p|p
  · exact ((b.2.2 t p).not_ge (a.1.le.trans a.2.1)).elim
  · subst u;exact a.1.symm.trans b.1
  · exact ((a.2.2 u p).not_ge (b.1.le.trans b.2.1)).elim

theorem total (M H : ℕ) (Z : Finset ℕ) :
    (pool M H Z).card = ∑ z ∈ Z, (cell M H z).card := by
  apply card_biUnion
  intro z _ y _ e
  exact disjoint_left.mpr fun _ f g => e (unique f g)

theorem reaches (lo : (bits M)^12 ≤ H) (hi : H ≤ M) (a : x ∈ Ico M (2*M))
    (e : x ∉ slow M) : ∃ z ∈ targets H, x ∈ cell M H z := by
  have q : ∃ i, i+bits M/400 ≤ limit M ∧ run x i ≤ (bits M)^12 := by
    by_contra! g
    exact e (mem_filter.mpr ⟨a,g⟩)
  obtain ⟨i,d,l⟩ := q
  obtain ⟨t,b,f⟩ := FloorUnion.least (P:=fun t => run x t ≤ H) ⟨i,l.trans lo⟩
  have v := f i (l.trans lo)
  have r : Landing H x (run x t) t :=
    ⟨rfl,b,fun j m => Nat.lt_of_not_ge (fun w => (f j w).not_gt m)⟩
  refine ⟨run x t,mem_Icc.mpr ⟨?_,b⟩,mem_filter.mpr ⟨a,t,by omega,r⟩⟩
  cases t with
  | zero => rw [run];have := (mem_Ico.mp a).1;omega
  | succ j =>
    have w := r.2.2 j (Nat.lt_succ_self j)
    rw [run];unfold T;split <;> omega

theorem mass (lo : (bits M)^12 ≤ H) (hi : H ≤ M) :
    let w := ∑ z ∈ targets H, (cell M H z).card
    w ≤ M ∧ M ≤ (slow M).card+w := by
  dsimp only
  rw [←total]
  have e : (Ico M (2*M)).card = M := by rw [Nat.card_Ico];omega
  constructor
  · apply le_trans _ e.le
    apply card_le_card
    intro x m
    obtain ⟨z,_,h⟩ := mem_biUnion.mp m
    exact (mem_filter.mp h).1
  · apply e.ge.trans
    apply le_trans _ (card_union_le ..)
    apply card_le_card
    intro x a
    by_cases h : x ∈ slow M
    · exact mem_union_left _ h
    exact mem_union_right _ (mem_biUnion.mpr (reaches lo hi a h))

theorem bound (lo : (bits M)^12 ≤ H) (hi : H ≤ M) (J : ℕ) :
    (late M J).card ≤ (slow M).card + load M H J := by
  unfold load
  rw [←total]
  apply le_trans _ (card_union_le ..)
  apply card_le_card
  intro x h
  obtain ⟨a,w⟩ := mem_filter.mp h
  by_cases e : x ∈ slow M
  · exact mem_union_left _ e
  obtain ⟨z,r,q⟩ := reaches lo hi a e
  obtain ⟨_,t,d,g⟩ := mem_filter.mp q
  apply mem_union_right
  refine mem_biUnion.mpr ⟨z,mem_filter.mpr ⟨r,?_⟩,q⟩
  rintro ⟨j,f,u,v⟩
  apply w
  refine ⟨t+j,by omega,?_⟩
  rw [Clock24.shifted,g.1]
  exact ⟨u,v⟩
#print axioms bound
#print axioms mass
end
end RapidWeights
