import UnitWordRange

/-! Minimum prefix deviation in inverse order, equivalently maximum
prefix deviation in chronological order. Ties favour the longest inverse
prefix, so the complementary forward clock is the first maximum. -/
namespace RecordSplit
open UnitWord Finset Competition.WordClock
noncomputable section

def fast (u : List ℕ) : Prop := ∀ a b, u = a ++ b → 10*b.sum ≤ 19*b.length

def deviation (w : List ℕ) : ℤ := 10*(w.sum:ℤ) - 19*w.length

theorem minimum (w : List ℕ) :
    ∃ u : List ℕ, u <+: w ∧ ∀ a : List ℕ, a <+: w →
      deviation u ≤ deviation a ∧ (deviation u = deviation a → a.length ≤ u.length) := by
  let I := w.inits.toFinset
  have m (a) : a ∈ I ↔ a <+: w := by simp [I,List.mem_inits]
  have ne : I.Nonempty := ⟨w,(m w).mpr ⟨[],by simp⟩⟩
  obtain ⟨b,hb,d⟩ := exists_min_image I deviation ne
  let J := I.filter fun a => deviation a = deviation b
  obtain ⟨u,hu,t⟩ := exists_max_image J List.length ⟨b,mem_filter.mpr ⟨hb,rfl⟩⟩
  obtain ⟨l,e⟩ := mem_filter.mp hu
  refine ⟨u,(m u).mp l,fun a ha => ?_⟩
  have p := (m a).mpr ha
  exact ⟨e.trans_le (d a p),fun q => t a (mem_filter.mpr ⟨p,q.symm.trans e⟩)⟩

def left (w : List ℕ) := Classical.choose (minimum w)
def right (w : List ℕ) := w.drop (left w).length

theorem concat (w : List ℕ) : w = left w ++ right w := by
  have l : left w <+: w := (Classical.choose_spec (minimum w)).1
  exact ((congrArg (fun z => z ++ right w) (List.prefix_iff_eq_take.mp l)).trans
    (List.take_append_drop _ _)).symm

theorem left_fast (w : List ℕ) : fast (left w) := by
  intro a b e
  have l : a <+: w := ⟨b ++ right w, by rw [←List.append_assoc,←e,←concat]⟩
  have d : deviation (left w) ≤ deviation a := ((Classical.choose_spec (minimum w)).2 a l).1
  rw [e] at d
  simp only [deviation,List.sum_append,List.length_append,Nat.cast_add] at d
  omega

theorem right_strict (w : List ℕ) {j : ℕ} (p : 0<j) (h : j ≤ (right w).length) :
    19*j < 10*((right w).take j).sum := by
  have l : left w ++ (right w).take j <+: w :=
    ⟨(right w).drop j, by rw [List.append_assoc,List.take_append_drop,←concat]⟩
  obtain ⟨d,t⟩ := (Classical.choose_spec (minimum w)).2 _ l
  change deviation (left w) ≤ _ at d
  change deviation (left w) = _ → _ ≤ (left w).length at t
  simp only [deviation,List.sum_append,List.length_append,List.length_take_of_le h,
    Nat.cast_add] at d t
  omega

theorem right_slow (w : List ℕ) : slow 0 (right w) := by
  intro j hj
  by_cases p : 0<j
  · exact (right_strict w p hj).le
  omega

theorem decode_append (y : ℕ) (u v : List ℕ) :
    decode y (v ++ u) = decode (decode y u) v := by
  induction v with
  | nil => rfl
  | cons e v ih => simp only [List.cons_append,decode,ih]

theorem valid_append (y : ℕ) (u v : List ℕ) :
    valid y (v ++ u) ↔ valid y u ∧ valid (decode y u) v := by
  induction v with
  | nil => simp [valid]
  | cons e v ih =>
    simp only [List.cons_append,valid,decode_append,ih]
    tauto

theorem endpoint_append (y : ℕ) (u v : List ℕ) :
    endpoint y (u ++ v) = endpoint (endpoint y u) v := by
  rw [endpoint,List.reverse_append,decode_append]
  rfl

theorem legal_append (y : ℕ) (u v : List ℕ) :
    legal y (u ++ v) ↔ legal y u ∧ legal (endpoint y u) v := by
  rw [legal,List.reverse_append,valid_append]
  rfl

theorem spec {w : List ℕ} {y : ℕ} (h : legal y w) :
    w = left w ++ right w ∧ fast (left w) ∧ slow 0 (right w) ∧
    legal y (left w) ∧ legal (endpoint y (left w)) (right w) ∧
    endpoint y w = endpoint (endpoint y (left w)) (right w) := by
  rw [concat w,legal_append] at h
  exact ⟨concat w,left_fast w,right_slow w,h.1,h.2,
    (congrArg (endpoint y) (concat w)).trans (endpoint_append ..)⟩

theorem split {w : List ℕ} {y : ℕ} (h : legal y w) :
    ∃ u v : List ℕ, w=u++v ∧ fast u ∧ slow 0 v ∧
      legal y u ∧ legal (endpoint y u) v ∧ endpoint y w = endpoint (endpoint y u) v :=
  ⟨left w,right w,spec h⟩

theorem forward {u : List ℕ} (h : fast u) {j : ℕ} (b : j ≤ u.length) :
    10*(u.reverse.take j).sum ≤ 19*j := by
  have e := h _ _ (List.take_append_drop (u.length-j) u).symm
  rw [List.take_reverse,List.sum_reverse]
  rw [List.length_drop,Nat.sub_sub_self b] at e
  exact e

#print axioms right_strict
#print axioms spec
#print axioms split
#print axioms forward
end
end RecordSplit
