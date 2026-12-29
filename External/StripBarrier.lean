-- Lean 4.30.0-rc2. Even a cross-product of opposite arms stays separate locally.
import StripCross
namespace StripBarrier
open Classical StripCross IslandRestart StripExtensions StripPrice Clock24 CrossScale
noncomputable section

theorem barrier {D i g x X h t u : ℕ}
    (p : 0<g) (w : 0< i) (q : Start D i g x X) (v : x+1=X ∨ X+1=x)
    (a : t∈passes D i g x X) (b : u<2^(16*g))
    (l : 2^h≤x+2^i*t) (r : 2^h≤X+2^i*u)
    (k : i+2*(16*g)+2≤h) (z : (i+16*g)*2^(D+16*g+1)+1<2^i)
    {m n : ℕ} (j : m≤ i+16*g) (J : n≤ i+16*g) (s : n≤m+16*g) (S : m≤n+16*g) :
    run (x+2^i*t) m ≠ run (X+2^i*u) n := by
  let R := (i+16*g)*2^(D+16*g+1)
  let B := 2^(i+16*g+1)
  have U : 2^(16*g)*B<2^h := by
    unfold B;rw [← pow_add]
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  have H : X+2^i*u+R≤x+2^i*t+B ∧ x+2^i*t+R≤X+2^i*u+B := by
    have g1 := Nat.mul_le_mul_left (2^i) (show t+1≤2^(16*g) from
      Finset.mem_range.mp (Finset.mem_filter.mp a).1)
    have g2 := Nat.mul_le_mul_left (2^i) (show u+1≤2^(16*g) from b)
    rw [Nat.mul_succ,← pow_add] at g1 g2
    unfold R B;rw [pow_succ 2 (i+16*g)];omega
  intro e
  have f := (Finset.mem_filter.mp a).2
  have c := f.1.1.2
  have d : ∀ j< i, ¬Hit D (X+2^i*u) j := fun j h => (lifts q u).2.1 j h.le
  have y : m=n ∧ odds (x+2^i*t) m=odds (X+2^i*u) n ∧
      X+2^i*u≤x+2^i*t+R ∧ x+2^i*t≤X+2^i*u+R := by
    rcases le_total m n with o|o
    · exact collision w c d o J s le_rfl H.1 H.2 (U.trans_le l) (U.trans_le r) e
    obtain ⟨i1,i2,i3,i4⟩ := collision w d c o j S le_rfl H.2 H.1 (U.trans_le r) (U.trans_le l) e.symm
    exact ⟨i1.symm,i2.symm,i4,i3⟩
  obtain ⟨rfl,oi,lo,hi⟩ := y
  have eq : t=u := by
    have z' : R+1<2^i := z
    rcases lt_trichotomy t u with g1|g1|g1
    · have h1 := Nat.mul_le_mul_left (2^i) (show t+1≤u from g1)
      rw [Nat.mul_succ] at h1;omega
    · exact g1
    have h2 := Nat.mul_le_mul_left (2^i) (show u+1≤t from g1)
    rw [Nat.mul_succ] at h2;omega
  subst u
  by_cases a0 : i≤m
  · have j1 := (f.2.1 (m-i) (by omega)).1
    rw [Nat.add_sub_of_le a0] at j1;omega
  have j1 := nested e (i-m)
  rw [Nat.add_sub_of_le (by omega : m≤ i)] at j1
  have e1 := (collision w c d (le_refl i) (by omega) (by omega) le_rfl H.1 H.2
    (U.trans_le l) (U.trans_le r) j1).2.1
  have j2 := f.1.2.2;omega
#print axioms barrier
end
end StripBarrier
