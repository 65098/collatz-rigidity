import RapidFiber
namespace RapidSites
open Finset Classical CrossScale FloorVisits RapidCut RapidBudget RapidFiber GridVisit TimedClock
noncomputable section
variable {M n J b x : ℕ}

def late (M J : ℕ) := (Ico M (2*M)).filter fun x => ¬visits 32 (limit M+J) x
def kept (M J : ℕ) := late M J \ PortResidualMask.blocked (bits M)
def slice (M J b : ℕ) := (kept M J).filter fun x => cheap x b
def sites (M J b : ℕ) := (Icc (2^(b-1)) (2^b)).filter fun z =>
    ¬visits 32 (bits M/200+J) z ∧ ∃ x ∈ slice M J b, ∃ t, Landing (2^b) x z t
def cloud (M n b z : ℕ) := (times M n b z).biUnion (fiber M n b z)

theorem size (p : 0<M) : 2*M ≤ 2^bits M ∧ 2^bits M ≤ 4*M := by
  have f : M < 2^(M.log2+1) := Nat.lt_log2_self
  have e := Nat.log2_self_le p.ne'
  unfold bits
  rw [pow_succ,pow_succ]
  rw [pow_succ] at f
  omega

theorem room (p : 0<M) (a : 2^60 ≤ bits M) :
    2^(3*bottom (bits M)) ≤ M := by
  have h := RapidBudget.room a
  have e : 3*bottom (bits M) ≤ M.log2 := by unfold bits at *;omega
  exact (Nat.pow_le_pow_right (by decide) e).trans (Nat.log2_self_le p.ne')

theorem track (p : 0<M) (a : 2^60 ≤ bits M) (l : b ∈ levels (bits M))
    (s : x ∈ Ico M (2*M)) (e : x ∉ PortResidualMask.blocked (bits M)) (m : cheap x b) :
    ∃ j, 200*j ≤ 969*bits M ∧ Landing (2^b) x (run x j) j ∧
      run x j ∈ Icc (2^(b-1)) (2^b) ∧ x ∈ cloud M (bits M) b (run x j) := by
  obtain ⟨t,d,f⟩ := m
  obtain ⟨r,g⟩ := mem_Icc.mp l
  obtain ⟨c,w⟩ := mem_Ico.mp s
  have h := room p a
  have q : 2^(b-1) ≤ x := (Nat.pow_le_pow_right (by decide) (by omega :
    b-1 ≤ 3*bottom (bits M))).trans (h.trans c)
  obtain ⟨j,o,y,z⟩ := RapidPath.landing a (w.le.trans (size p).1) e r q
  have eq : j=t := by
    rcases lt_trichotomy j t with h|h|h
    · exact ((d.2.2 j h).not_ge y.2.1).elim
    · exact h
    · exact ((y.2.2 t h).not_ge d.2.1).elim
  subst t
  have F : x ∈ fiber M (bits M) b (run x j) j := mem_filter.mpr ⟨s,e,y,f⟩
  exact ⟨j,o,y,mem_Icc.mpr ⟨z,y.2.1⟩,
    mem_biUnion.mpr ⟨j,mem_filter.mpr ⟨mem_range.mpr (by omega),x,F⟩,F⟩⟩

theorem hit (p : 0<M) (a : 2^60 ≤ bits M) (l : b ∈ levels (bits M))
    (m : x ∈ slice M J b) :
    ∃ z ∈ sites M J b, x ∈ cloud M (bits M) b z := by
  obtain ⟨k,f⟩ := mem_filter.mp m
  obtain ⟨u,e⟩ := mem_sdiff.mp k
  obtain ⟨s,v⟩ := mem_filter.mp u
  obtain ⟨j,o,y,z,w⟩ := track p a l s e f
  have miss : ¬visits 32 (bits M/200+J) (run x j) := by
    rintro ⟨i,I,u1,u2⟩
    apply v
    refine ⟨j+i,by unfold limit;omega,?_⟩
    rw [Clock24.shifted]
    exact ⟨u1,u2⟩
  exact ⟨run x j,mem_filter.mpr ⟨z,miss,x,m,j,y⟩,w⟩

theorem localRow (p : 0<M) (a : 2^60 ≤ bits M) (l : b ∈ levels (bits M))
    {S Z : Finset ℕ} (hz : Z ⊆ Icc (2^(b-1)) (2^b)) (sub : S ⊆ Z.biUnion (cloud M (bits M) b)) :
    S.card * 2^b ≤ Z.card * (span (bits M)*(48245*M)) := by
  let n := bits M
  obtain ⟨r,g⟩ := mem_Icc.mp l
  have h := RapidBudget.room a
  have sb : 2^b ≤ M := (Nat.pow_le_pow_right (by decide)
    (by omega : b ≤ 3*bottom (bits M))).trans (room p a)
  apply (Nat.mul_le_mul_right _ ((card_le_card sub).trans card_biUnion_le)).trans
  rw [sum_mul,←smul_eq_mul Z.card,←sum_const]
  apply sum_le_sum
  intro z y
  have q := (mem_Icc.mp (hz y)).1
  apply (Nat.mul_le_mul_right _ (show (cloud M n b z).card ≤
    ∑ t ∈ times M n b z, (fiber M n b z t).card from card_biUnion_le)).trans
  apply le_trans _ (Nat.mul_le_mul_right _ (narrow p (size p).1 r (by omega) q))
  rw [sum_mul,←smul_eq_mul (times M n b z).card,←sum_const]
  apply sum_le_sum
  intro t T
  exact width sb r q (Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp T).1))

theorem row (p : 0<M) (a : 2^60 ≤ bits M) (l : b ∈ levels (bits M)) (J : ℕ) :
    (slice M J b).card * 2^b ≤ (sites M J b).card * (span (bits M)*(48245*M)) := by
  let n := bits M
  have sub : slice M J b ⊆ (sites M J b).biUnion (cloud M n b) := by
    intro x m
    exact mem_biUnion.mpr (hit p a l m)
  exact localRow p a l (filter_subset ..) sub

theorem localCover (p : 0<M) (a : 2^60 ≤ bits M) {S : Finset ℕ} (sub : S ⊆ Ico M (2*M) \ PortResidualMask.blocked (bits M)) :
    S.card*(levels (bits M)).card ≤
      2*∑ b ∈ levels (bits M), (S.filter fun x => cheap x b).card := by
  have cnt (b : ℕ) : (S.filter fun x => cheap x b).card =
      ∑ x ∈ S, if cheap x b then (1:ℕ) else 0 := by simp
  simp_rw [cnt]
  rw [sum_comm,mul_sum,←smul_eq_mul (S).card,←sum_const]
  apply sum_le_sum
  intro x m
  obtain ⟨u,e⟩ := mem_sdiff.mp (sub m)
  obtain ⟨c,w⟩ := mem_Ico.mp u
  rw [sum_boole]
  exact many a (w.le.trans (size p).1) e
    ((Nat.pow_le_pow_right (by decide) (Nat.sub_le _ 1)).trans ((room p a).trans c))
theorem cover (p : 0<M) (a : 2^60 ≤ bits M) (J : ℕ) :
    (kept M J).card*(levels (bits M)).card ≤
      2*∑ b ∈ levels (bits M), (slice M J b).card := by
  exact localCover p a (sdiff_subset_sdiff (filter_subset ..) (Subset.refl _))
#print axioms row
#print axioms cover
end
end RapidSites
