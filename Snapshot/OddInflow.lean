import FirstJoin

namespace FirstJoin

def ExtraParent (base parent : Nat) : Prop :=
  parent % 2 = 1 ∧ parent % 3 ≠ 0 ∧ base < parent ∧ parent < 2 * base ∧
    3 * parent + 1 = 4 * base

theorem extra_of_residue (base : Nat) (large : 1 < base)
    (residue : base % 9 = 1 ∨ base % 9 = 4) :
    ExtraParent base ((4 * base - 1) / 3) := by
  unfold ExtraParent
  rcases residue with residue | residue <;> omega

theorem extra_within_four (base : Nat) (large : 1 < base) (unit : base % 3 ≠ 0) :
    ∃ value parent, (value = base ∨ value = 2 * base ∨
      value = 4 * base ∨ value = 8 * base) ∧ ExtraParent value parent := by
  have cases9 : base % 9 = 1 ∨ base % 9 = 4 ∨ base % 9 = 2 ∨
      base % 9 = 5 ∨ base % 9 = 7 ∨ base % 9 = 8 := by omega
  rcases cases9 with residue | residue | residue | residue | residue | residue
  · exact ⟨base, _, .inl rfl, extra_of_residue base large (.inl residue)⟩
  · exact ⟨base, _, .inl rfl, extra_of_residue base large (.inr residue)⟩
  · exact ⟨2 * base, _, .inr (.inl rfl), extra_of_residue _ (by omega) (by omega)⟩
  · exact ⟨2 * base, _, .inr (.inl rfl), extra_of_residue _ (by omega) (by omega)⟩
  · exact ⟨4 * base, _, .inr (.inr (.inl rfl)), extra_of_residue _ (by omega) (by omega)⟩
  · exact ⟨8 * base, _, .inr (.inr (.inr rfl)), extra_of_residue _ (by omega) (by omega)⟩

theorem step_double (base : Nat) : step (2 * base) = base := by
  unfold step
  split <;> omega

theorem even_landing_included {base : Nat} {source : Nat → Nat}
    (large : 0 < base) (hs : Walk source)
    (hit : LandsAt source (2 * base) (2 * base)) : LandsAt source base base := by
  obtain ⟨moment, eq, _, before⟩ := hit
  have next : source (moment + 1) = base := by rw [hs, eq, step_double]
  refine ⟨moment + 1, next, by omega, ?_⟩
  intro earlier lt
  by_cases prior : earlier < moment
  · have high := before earlier prior
    omega
  · have same : earlier = moment := by omega
    rw [same, eq]
    omega

theorem extra_landing_disjoint {base parent : Nat} {source : Nat → Nat}
    (hs : Walk source) (extra : ExtraParent base parent)
    (hit : LandsAt source parent parent) :
    LandsAt source base base ∧ ¬ LandsAt source (2 * base) (2 * base) := by
  obtain ⟨odd, _, gt, lt, formula⟩ := extra
  obtain ⟨moment, eq, _, before⟩ := hit
  have first : source (moment + 1) = 4 * base := by
    rw [hs, eq]
    unfold step
    rw [if_neg (by omega)]
    exact formula
  have second : source (moment + 2) = 2 * base := by
    rw [hs, first, show 4 * base = 2 * (2 * base) by omega, step_double]
  have third : source (moment + 3) = base := by rw [hs, second, step_double]
  have high : AboveUntil source base (moment + 3) := by
    intro earlier prior
    by_cases early : earlier < moment
    · have above := before earlier early
      omega
    · have possibilities : earlier = moment ∨ earlier = moment + 1 ∨ earlier = moment + 2 := by omega
      rcases possibilities with h | h | h <;> rw [h] <;> omega
  refine ⟨⟨_, third, by omega, high⟩, ?_⟩
  rintro ⟨other, doubleHit, _, prior⟩
  by_cases late : moment < other
  · have comparison := prior moment late
    omega
  · have next : source (other + 1) = base := by rw [hs, doubleHit, step_double]
    have contradiction := high (other + 1) (by omega)
    omega

def DropsTo (route : Nat → Nat) (base : Nat) : Prop :=
  ∃ duration, 0 < duration ∧ route duration = base ∧
    ∀ pos, pos < duration → route 0 ≤ route pos

theorem arbitrary_odd_transfer {base : Nat} {source route : Nat → Nat}
    (hs : Walk source) (hr : Walk route) (gt : base < route 0)
    (lt : route 0 < 2 * base) (drop : DropsTo route base)
    (hit : LandsAt source (route 0) (route 0)) :
    LandsAt source base base ∧ ¬ LandsAt source (2 * base) (2 * base) := by
  obtain ⟨duration, positive, endAt, above⟩ := drop
  obtain ⟨moment, eq, _, before⟩ := hit
  have tail := same_tail hs hr eq
  simp only [Nat.zero_add] at tail
  have reached := (tail duration).trans endAt
  have high : AboveUntil source base (moment + duration) := by
    intro earlier prior
    by_cases early : earlier < moment
    · have upper := before earlier early
      omega
    · have align := tail (earlier - moment)
      rw [show moment + (earlier - moment) = earlier by omega] at align
      have aboveAt := above (earlier - moment) (by omega)
      omega
  refine ⟨⟨_, reached, by omega, high⟩, ?_⟩
  rintro ⟨other, doubleHit, _, prior⟩
  by_cases late : moment < other
  · have comparison := prior moment late
    omega
  · have next : source (other + 1) = base := by rw [hs, doubleHit, step_double]
    have distinct : other ≠ moment := by
      intro same
      rw [same] at doubleHit
      omega
    have contradiction := high (other + 1) (by omega)
    omega

#print axioms extra_within_four
#print axioms even_landing_included
#print axioms extra_landing_disjoint
#print axioms arbitrary_odd_transfer

end FirstJoin
