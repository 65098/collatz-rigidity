import IslandPortMulti

namespace DepthGrid
open Finset Classical

private theorem shifts {h L n : ℕ} (p : 0<L) (b : 128*L≤h) (u : n*L≤h)
    (f : ℕ → ℕ) (v : ∀ r, f r ≤ n) (a : h ≤ 32*(L+∑ r∈range L, f r)) :
    L ≤ 128*((range L).filter (fun r => h≤128*L*f r)).card := by
  let Q := fun r => h≤128*L*f r
  have w (r : ℕ) : 128*L*f r ≤ h + (if Q r then 128*h else 0) := by
    split
    · have t := (Nat.mul_le_mul_right L (v r)).trans u
      rw [mul_comm (f r)] at t
      rw [mul_assoc]
      omega
    · unfold Q at *
      omega
  have d := sum_le_sum (s:=range L) (fun r _ => w r)
  rw [← mul_sum,sum_add_distrib,← sum_filter,sum_const,sum_const,
    card_range,smul_eq_mul,smul_eq_mul] at d
  have k : 3*h ≤ 128*(∑ r∈range L, f r) := by omega
  have e := Nat.mul_le_mul_left L k
  rw [← mul_assoc, ← mul_assoc, mul_comm L 128] at e
  apply Nat.le_of_mul_le_mul_right _ (show 0<h by omega)
  rw [mul_assoc 128, mul_left_comm 128]
  change L*h ≤ ((range L).filter Q).card*(128*h)
  rw [mul_assoc L 3, mul_left_comm L 3] at e
  have w1 : 3*(L*h) ≤ L*h + ((range L).filter Q).card*(128*h) := e.trans d
  omega

private theorem chooseShift {S : Finset ℕ} {L : ℕ} (p : 0<L)
    (Q : ℕ → ℕ → Prop) [∀ x r, Decidable (Q x r)]
    (a : ∀ x∈S, L≤128*((range L).filter (Q x)).card) :
    ∃ r∈range L, S.card≤128*(S.filter (fun x => Q x r)).card := by
  obtain ⟨r,m,v⟩ := exists_max_image (range L)
    (fun r => (S.filter (fun x => Q x r)).card) ⟨0,mem_range.mpr p⟩
  refine ⟨r,m,Nat.le_of_mul_le_mul_right ?_ p⟩
  have d := sum_le_sum a
  rw [sum_const,smul_eq_mul,← mul_sum] at d
  have e : (∑ x ∈ S, ((range L).filter (Q x)).card) =
      ∑ i∈range L, (S.filter (fun x => Q x i)).card := by
    have count (A : Finset ℕ) (f : ℕ → Prop) [DecidablePred f] : (A.filter f).card = ∑ x∈A, if f x then 1 else 0 := by
      rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
    simp_rw [count]
    rw [sum_comm]
  rw [e] at d
  have t := sum_le_card_nsmul _ _ _ v
  rw [card_range,smul_eq_mul,mul_comm L] at t
  rw [mul_assoc 128]
  exact d.trans (Nat.mul_le_mul_left _ t)

/-- Choose one common shift of a spaced grid, discarding the final incomplete block. -/
theorem grid {S : Finset ℕ} {h L : ℕ} (_ne : S.Nonempty) (p : 0<L) (b : 128*L≤h)
    (Good : ℕ → ℕ → Prop)
    (a : ∀ x∈S, h≤32*((Icc (h/16) (h/8)).filter (Good x)).card) :
    ∃ (n : ℕ) (D : ℕ→ℕ) (T : Finset ℕ), T⊆S ∧ S.card≤128*T.card ∧ n*L≤h ∧
      (∀ d<n, D d∈Icc (h/16) (h/8)) ∧ (∀ d<n, ∀ e<n, d<e → D d+L≤D e) ∧
      ∀ x∈T, h≤128*L*((range n).filter (fun d => Good x (D d))).card := by
  let W := h/8+1-h/16
  let n := W/L
  let D := fun r d => h/16+r+d*L
  let F := fun x r => (range n).filter (fun d => Good x (D r d))
  let Q := fun x r => h≤128*L*(F x r).card
  have u : n*L≤W := Nat.div_mul_le_self _ _
  have v : W < n*L+L := by
    have t := Nat.mod_add_div W L
    rw [mul_comm L] at t
    unfold n
    have := Nat.mod_lt W p
    omega
  have l : W≤h := by unfold W; omega
  have many (x) (hx : x∈S) : L≤128*((range L).filter (Q x)).card := by
    apply shifts p b (u.trans l) (fun r => (F x r).card)
      (fun r => (card_le_card (filter_subset _ _)).trans (card_range _).le)
    let B := fun r => (F x r).image (D r)
    have sub : (Icc (h/16) (h/8)).filter (Good x) ⊆
        Ico (h/16+n*L) (h/8+1) ∪ (range L).biUnion B := by
      intro y hy
      obtain ⟨t,g⟩ := mem_filter.mp hy
      obtain ⟨lo,hi⟩ := mem_Icc.mp t
      by_cases e : h/16+n*L≤y
      · exact mem_union_left _ (mem_Ico.mpr ⟨e,by omega⟩)
      let z := y-h/16
      have hz : z/L<n := (Nat.div_lt_iff_lt_mul p).mpr (by unfold z; omega)
      have eq : D (z%L) (z/L) = y := by
        unfold D
        rw [mul_comm (z/L),add_assoc,Nat.mod_add_div]
        unfold z
        omega
      exact mem_union_right _ (mem_biUnion.mpr ⟨z%L,mem_range.mpr (Nat.mod_lt z p),
        mem_image.mpr ⟨z/L,mem_filter.mpr ⟨mem_range.mpr hz,by rw [eq];exact g⟩,eq⟩⟩)
    apply (a x hx).trans
    apply Nat.mul_le_mul_left
    apply ((card_le_card sub).trans (card_union_le _ _)).trans
    apply Nat.add_le_add
    · rw [Nat.card_Ico]
      unfold W at v
      omega
    exact card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le)
  obtain ⟨r,m,w⟩ := chooseShift (S:=S) p Q many
  refine ⟨n,D r,S.filter (fun x => Q x r),filter_subset _ _,w,u.trans l,?_,?_,
    fun _ hx => (mem_filter.mp hx).2⟩
  · intro d hd
    have q := Nat.mul_le_mul_right L (Nat.succ_le_of_lt hd)
    rw [Nat.succ_mul] at q
    have := mem_range.mp m
    unfold D
    unfold W at u
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  intro d _ e _ de
  have q := Nat.mul_le_mul_right L (Nat.succ_le_of_lt de)
  rw [Nat.succ_mul] at q
  unfold D
  omega

open Lean in
run_cmd do
  let n := `DepthGrid.grid
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in [`Finset.card_biUnion_le, `Nat.mod_add_div, `Nat.div_lt_iff_lt_mul] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"

end DepthGrid
