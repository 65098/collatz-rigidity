-- Lean 4.30.0-rc2. Charge low-frequency appearances once per preceding incidence.
import StripPoolRank
namespace StripPoolTerminal
open ForestGateFamily GuardLinkFan Finset Classical GateTest Filter
open StripPoolSample StripPoolPolicy StripPoolBlind StripPoolOnline StripPoolWindow StripPoolRank
open IslandPortRatioPoolWord IslandPortRatioPalette IslandPortRatioOrdered ForestPoolPairs
noncomputable section
variable {n i j : ℕ} {f : ℕ → Sample n} {V : Finset ℕ}
def demand (n : ℕ) := 2^(15*height n/1000)
def rare (f : ℕ → Sample n) (i : ℕ) :=
  (words (F f i)).filter fun y => (seen f i y).card<demand n
def good (f : ℕ → Sample n) (i : ℕ) := ∀ y∈finalWords f i,demand n≤(seen f i y).card

theorem terminal (a : 2^128≤n) (o : Ordered (count n) (fun _ => True) f)
    (b : j<count n) (l : i<j) (k : key (F f i)=key (F f j)) :
    Disjoint (finalWords f i) (words (F f j)) := by
  apply disjoint_left.mpr
  intro y u v
  obtain ⟨x,t,rfl⟩ := mem_image.mp u
  obtain ⟨s,g⟩ := mem_filter.mp t
  exact (IslandPortRatioLotPolicy.noRepeat a o b l k s v).1 g

theorem volume (a : 2^128≤n) (o : Ordered (count n) (fun _ => True) f)
    (c : Chose (popular n) f (count n)) (b : i<count n) :
    finalWords f i⊆words (F f i) ∧ (finalWords f i).card=num n := by
  have p := peerReal (o.1 i b).1.1
  have q := p.1.2.2.2.2.2.2.1 _ p.2.2
  have m := (ForestCoreSync.matching q.1.1.1.1.1.1.1.1 ((F f i).D (F f i).v).c ((F f i).D (F f i).v).c).2
  refine ⟨image_mono (fun x => word (atRow (F f i) x)) (show stops f i⊆rows (F f i) from filter_subset ..),?_⟩
  rw [finalWords,card_image_of_injOn (s:=stops f i) (f:=fun x => word (atRow (F f i) x)) (by
    intro x u y v h
    have l := (mem_filter.mp u).1
    have r := (mem_filter.mp v).1
    exact m (mem_erase.mp l).2 (mem_erase.mp r).2 (same a p p rfl l r h _).2)]
  exact (chosen c b).1

theorem scarce (a : 2^128≤n) (o : Ordered (count n) (fun _ => True) f)
    (s : V⊆range (count n)) (k : ∀ i∈V,∀ j∈V,key (F f i)=key (F f j)) :
    ∑ i∈V,(rare f i).card ≤ 2^bits n*demand n := by
  let U := range (2^bits n)
  have sub (i) (u : i∈V) : rare f i⊆U :=
    (filter_subset ..).trans (supply a (peerReal (o.1 i (mem_range.mp (s u))).1.1)).1
  have e (i) (u : i∈V) : rare f i=U.filter fun y => y∈rare f i := by
    ext y;exact ⟨fun h => mem_filter.mpr ⟨sub i u h,h⟩,fun h => (mem_filter.mp h).2⟩
  rw [sum_congr rfl (fun i u => congrArg card (e i u))]
  simp_rw [card_filter]
  rw [sum_comm,←show U.card=2^bits n from card_range _,←smul_eq_mul,←sum_const]
  apply sum_le_sum
  intro y _
  rw [←card_filter]
  let W := V.filter fun i => y∈rare f i
  rcases W.eq_empty_or_nonempty with h|h
  · change W.card≤_;simp [h]
  let i := W.max' h
  have u : i∈W := max'_mem ..
  obtain ⟨w,r⟩ := mem_filter.mp u
  have g := (mem_filter.mp r).2
  have q : W⊆insert i (seen f i y) := by
    intro j v
    obtain ⟨x,z⟩ := mem_filter.mp v
    exact mem_insert.mpr (or_iff_not_imp_left.mpr fun ne => mem_filter.mpr
      ⟨mem_range.mpr (lt_of_le_of_ne (le_max' W j v) ne),k j x i w,(mem_filter.mp z).1⟩)
  exact (card_le_card q).trans ((card_insert_le ..).trans g)

theorem low (a : 2^128≤n) (o : Ordered (count n) (fun _ => True) f)
    (c : Chose (popular n) f (count n)) (b : i<count n) (p : ¬good f i) :
    N n-1≤(rare f i).card+num n := by
  unfold good at p
  push Not at p
  obtain ⟨y,u,l⟩ := p
  obtain ⟨x,t,rfl⟩ := mem_image.mp u
  have sub : words (F f i)⊆rare f i∪finalWords f i := by
    intro y h
    obtain ⟨z,d,rfl⟩ := mem_image.mp h
    by_cases g : z∈stops f i
    · exact mem_union_right _ (mem_image_of_mem _ g)
    exact mem_union_left _ (mem_filter.mpr ⟨mem_image_of_mem _ d,
      lt_of_le_of_lt ((chosen c b).2 x t z d g) l⟩)
  have r := (supply a (peerReal (o.1 i b).1.1)).2
  rw [←(volume a o c b).2]
  exact r.trans ((card_le_card sub).trans (card_union_le ..))

#print axioms terminal
#print axioms volume
#print axioms scarce
#print axioms low
end
end StripPoolTerminal
