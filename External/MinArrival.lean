import TimedPrefix
namespace MinArrival
open Finset Classical CrossScale Filter Topology TimedClock TimedFloor TimedMinimum RapidWeights
open FloorVisits
noncomputable section
variable {M n x i j z : ℕ}

def base (n : ℕ) := 2^(d n)
def nominal (n : ℕ) := limit (base n)
def pending (n : ℕ) := unresolved (base n)
def good (M x : ℕ) :=
  x ∉ LoadMask.except M ∧ ∃ z ∈ targets (H (bits M)), ∃ t,
    Landing (H (bits M)) x z t ∧ settled z (nominal (bits M))
def exceptions (M : ℕ) := LoadMask.except M ∪ RapidShort.slow M ∪
  pool M (H (bits M)) (pending (bits M))

theorem geometry (n : ℕ) : Ico (base n) (2*base n) = targets (H n) := by
  rw [interval,StreamClock.shell,pow_succ',base]

theorem subset (n : ℕ) : pending n ⊆ targets (H n) := by
  rw [←geometry]
  exact filter_subset ..

theorem grows : Tendsto base atTop atTop := by
  apply tendsto_atTop_mono (f:=fun n : ℕ => n) _ tendsto_id
  intro n
  change n ≤ base n
  exact Nat.lt_log2_self.le.trans (Nat.pow_le_pow_right (by decide) (by unfold d;omega))

theorem thin (c : ℕ) : ∀ᶠ M in atTop, c*(pending (bits M)).card ≤ H (bits M) := by
  filter_upwards [(grows.comp RapidLimit.large).eventually (small c)] with M w
  change c*(pending (bits M)).card < base (bits M) at w
  unfold base at w
  unfold H
  rw [pow_succ]
  omega

theorem pending_mem (n y : ℕ) (r : y ∈ targets (H n)) (u : ¬settled y (nominal n)) : y ∈ pending n := by
  unfold pending unresolved
  rw [geometry]
  exact mem_filter.mpr ⟨r,u⟩

theorem rescue {Y J : ℕ} {Z : Finset ℕ} (lo : (bits M)^12 ≤ Y) (v : Y ≤ M)
    (h : ∀ y ∈ targets Y, ¬settled y J → y ∈ Z) (a : x ∈ Ico M (2*M)) (f : x ∉ RapidShort.slow M)
    (e : x ∉ pool M Y Z) :
    ∃ z ∈ targets Y, ∃ t, Landing Y x z t ∧ settled z J := by
  obtain ⟨y,r,g⟩ := reaches lo v a f
  obtain ⟨_,t,_,w⟩ := mem_filter.mp g
  refine ⟨y,r,t,w,?_⟩
  by_contra b
  exact e (mem_biUnion.mpr ⟨y,h y r b,g⟩)

theorem obtainGood (v : H (bits M) ≤ M) (a : x ∈ Ico M (2*M)) (u : x ∉ exceptions M) :
    good M x := by
  have peel {A B : Finset ℕ} (e : x ∉ A ∪ B) : x ∉ A ∧ x ∉ B :=
    ⟨fun h => e (mem_union_left _ h),fun h => e (mem_union_right _ h)⟩
  unfold exceptions at u
  have j := peel u
  have b := peel j.1
  exact ⟨b.1,rescue (M:=M) (x:=x) (Y:=H (bits M)) (Z:=pending (bits M))
    (J:=nominal (bits M)) (height (bits M)).1 v (pending_mem (bits M)) a b.2 j.2⟩

theorem cover (M : ℕ) :
    (exceptions M).card ≤ (LoadMask.except M).card + (RapidShort.slow M).card +
    LoadSum.weight M (H (bits M)) (pending (bits M)) := by
  have cost {A B D : Finset ℕ} : (A ∪ B ∪ D).card ≤ A.card + B.card + D.card :=
    (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le A B) _)
  unfold LoadSum.weight
  rw [←total]
  exact cost

theorem negligible (c : ℕ) : ∀ᶠ M in atTop, c*(exceptions M).card < M := by
  obtain ⟨D,_,f⟩ := StreamScale.small (3*c)
  filter_upwards [LoadMiddle.negligible (3*c),RapidGoal.negligible (3*c),thin D,f] with M h a b g
  obtain ⟨l,r⟩ := height (bits M)
  have y := g _ l r _ (subset _) b
  have w := cover M
  linarith only [h,a,y,Nat.mul_le_mul_left (3*c) w]

def first (x j : ℕ) := (∀ t, run x j ≤ run x t) ∧ ∀ t<j, run x j < run x t

theorem firstAfter {B L : ℕ} (f : Landing B x z i) (s : settled z L) :
    ∃ j, first x j ∧ i ≤ j ∧ j ≤ i+L := by
  obtain ⟨t,l,w⟩ := s
  obtain ⟨j,b,r⟩ := FloorUnion.least (P:=fun j => run x j ≤ run z t)
    ⟨i+t,by dsimp only;rw [Clock24.shifted,f.1]⟩
  have u := r (i+t) (by rw [Clock24.shifted,f.1])
  have p : run z t ≤ B := (w 0).trans f.2.1
  refine ⟨j,⟨?_,?_⟩,le_of_not_gt fun g => (f.2.2 j g).not_ge (b.trans p),by omega⟩
  · intro k
    rcases lt_or_ge k i with h|h
    · exact (b.trans p).trans (f.2.2 k h).le
    obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Clock24.shifted,f.1]
    exact b.trans (w _)
  intro k h
  exact lt_of_not_ge fun g => h.not_ge (r k (g.trans b))
#print axioms negligible
end
end MinArrival
