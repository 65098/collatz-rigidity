-- Lean 4.30.0-rc2. A whole interval of Full tests from one discrepancy budget.
import StripBarrier
namespace StripMany
open Classical StripExtensions IslandRestart StripNoise Clock24 CrossScale ChargeLanding
noncomputable section

def Normal (n i x : ℕ) := ¬deviant n (run x i) n

theorem balance {n i x : ℕ} (p : Normal n i x) {t : ℕ} (v : t≤n) :
    2*odds x (i+t)≤2*odds x i+t+radius n ∧
    2*odds x i+t≤2*odds x (i+t)+radius n := by
  have r : ¬(t+radius n<2*odds (run x i) t ∨ 2*odds (run x i) t+radius n<t) :=
    fun c => p ⟨t,v,c⟩
  rw [splitOdds];omega

theorem renew {n i x g t : ℕ} (p : Normal n i x)
    (w : 16*radius n ≤ g) (v : t+16*g≤n) :
    ¬GuardClockTail.breach (16*g) (run x (i+t)) (16*g) := by
  rintro ⟨j,l,c⟩
  have a := balance p (by omega : t≤n)
  have b := balance p (by omega : t+j≤n)
  rw [← add_assoc i t j,splitOdds x (i+t) j] at b
  omega

theorem arrive {n i x D : ℕ} (p : Normal n i x) (q : First D x i)
    (j : ℕ) (v : 6*(j+radius n)≤n) :
    ∃ t≤6*(j+radius n), First (D+j) x (i+t) := by
  let w := 6*(j+radius n)
  have o : 8*odds (run x i) w + 5*j≤5*w := by
    have u := (balance p v).1
    rw [splitOdds] at u
    unfold w;omega
  have e : 3^odds (run x i) w * 2^j≤2^w := by
    apply (Nat.pow_le_pow_iff_left (by decide : 5≠0)).mp
    rw [mul_pow,← pow_mul,← pow_mul,← pow_mul,mul_comm (odds _ _),pow_mul 3]
    apply (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 3^5≤2^8) _)).trans
    rw [← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have h : Hit (D+j) x (i+w) := IslandLadder.compose.mpr (Nat.mul_le_mul q.1 e)
  have a : ∃ z, Hit (D+j) x z := ⟨_,h⟩
  have f : First (D+j) x (Nat.find a) := ⟨Nat.find_spec a,fun _ l => Nat.find_min a l⟩
  have r := StripClock.first_le q f (by omega)
  have m := Nat.find_min' a h
  exact ⟨Nat.find a-i,by unfold w at m;omega,by rw [Nat.add_sub_of_le r];exact f⟩

def Suite (D i g n J x X : ℕ) :=
  ∀ j≤J, ∃ t b, t≤6*(j+radius n) ∧ t+16*b≤n ∧
    g≤b+radius n ∧ b≤g+radius n ∧ Full (D+j) (i+t) b x X

theorem many {D i g x X n J : ℕ} (z : Start D i g x X)
    (q : 32*radius n≤g) (v : 6*J+17*g≤n)
    (p : Normal n i x) (P : Normal n i X) : Suite D i g n J x X := by
  have e : 0<radius n := by unfold radius;positivity
  have r (t : ℕ) (l : t≤n) :
      odds x (i+t)+g≤odds X (i+t)+radius n ∧
      odds X (i+t)≤odds x (i+t)+g+radius n := by
    have u := balance p l
    have w := balance P l
    have := z.2.2
    omega
  intro j a
  obtain ⟨t,b,f⟩ := arrive p z.1 j (by omega)
  have u := r t (by omega)
  let c := odds X (i+t)-odds x (i+t)
  have h : g≤c+radius n ∧ c≤g+radius n := by unfold c;omega
  have s : Start (D+j) (i+t) c x X := by
    refine ⟨f,?_,by unfold c;omega⟩
    intro k l gk
    by_cases w : k≤ i
    · exact z.2.1 k w ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
        (show D≤D+j by omega))).trans gk)
    have a1 := r (k-i) (by omega)
    rw [Nat.add_sub_of_le (by omega : i≤k)] at a1
    rcases lt_or_eq_of_le l with l1|l1
    · exact f.2 _ l1 ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
        (show odds x k≤odds X k by omega))).trans gk)
    subst k
    have o := IslandRestart.same f (show First (D+j) X (i+t) from
      ⟨gk,fun j1 lt hit => by
        by_cases y : j1≤ i
        · exact z.2.1 j1 y ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
            (show D≤D+j by omega))).trans hit)
        have d := r (j1-i) (by omega)
        rw [Nat.add_sub_of_le (by omega : i≤j1)] at d
        exact f.2 _ lt ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
          (show odds x j1≤odds X j1 by omega))).trans hit)⟩)
    omega
  refine ⟨t,c,b,by omega,h.1,h.2,full (by omega) s
    (renew p (by omega) (by omega)) (renew P (by omega) (by omega))⟩
#print axioms arrive
#print axioms many
end
end StripMany
