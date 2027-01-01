import ForestPairRead

namespace LeftRead
open ForestGateFamily FloorVisits Clock24 CrossScale ForestPairDecode

theorem unique {r u p x y : ℕ} (P : x%2^r=y%2^r)
    (A : (x%2^u=y%2^u ↔ run x u%3^p=run y u%3^p) ∧
      ∀ d,r≤d → d<u → (Diverge x y d ↔ Readable u p (run x u) (run y u) d)) :
    run x u%3^p ≠ run y u%3^p ↔
      ∃! d, r≤d ∧ d<u ∧ Readable u p (run x u) (run y u) d := by
  classical
  constructor
  · intro ne
    have fail : ∃ i,i<u ∧ run x i%2≠run y i%2 := by
      by_contra! h
      exact ne (A.1.mp (ForestMixedPrefix.converse h))
    let j := Nat.find fail
    have spec : j<u ∧ run x j%2≠run y j%2 := Nat.find_spec fail
    have low : r≤j := le_of_not_gt fun l => spec.2 ((ForestMixedPrefix.prefix P j l.le).2 l)
    have first : Diverge x y j := by
      refine ⟨ForestMixedPrefix.converse ?_,spec.2⟩
      intro i I
      exact by_contra fun e => Nat.find_min fail I ⟨I.trans spec.1,e⟩
    refine ⟨j,⟨low,spec.1,(A.2 j low spec.1).mp first⟩,?_⟩
    rintro d ⟨l,h,e⟩
    have D := (A.2 d l h).mpr e
    exact le_antisymm
      (le_of_not_gt fun t => spec.2 ((ForestMixedPrefix.prefix D.1 j t.le).2 t))
      (Nat.find_min' fail ⟨h,D.2⟩)
  · rintro ⟨d,⟨l,h,e⟩,_⟩ eq
    exact ((A.2 d l h).mpr e).2 ((ForestMixedPrefix.prefix (A.1.mpr eq) d h.le).2 h)

#print axioms unique
end LeftRead
