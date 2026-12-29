import TimedPairs
namespace TimedVariance
open Finset Classical TimedShift TimedRows TimedMean TimedPairs GridSpread GridAverage
noncomputable section
variable {N w B R a : ℕ}

theorem internal (g : FuseTime.Ready a) (k : FuseWarm.K a+51 ≤ R)
    (p : 0<R) (z : 0<B) (d : w ≤ 2^(R*R)) (l : 32*2^(steps B R) ≤ N*w) (J : ℕ) :
    B*(∑ i ∈ range N, row J w N i*(w-row J w N i)) ≤ 514*(N*w)*w := by
  let t := steps B R
  apply (Nat.mul_le_mul_left B (sum_le_sum (s:=range N) fun i _ =>
    perRow J N w i t l)).trans
  rw [sum_comm,mul_sum]
  apply le_trans _ (show (∑ _ ∈ range w, 514*(N*w)) ≤ 514*(N*w)*w by simp [mul_comm])
  apply sum_le_sum
  intro c h
  have f := cost (D:=1) rfl g p k z ((mem_range.mp h).le.trans d)
    (by omega : 2^(steps B R) ≤ N*w) (N*w)
  unfold TimedShift.errors at f
  rw [blocks] at f
  simpa only [one_mul,Nat.add_assoc] using f

theorem balance (N w J : ℕ) :
    spread N (row J w N) + 2*N*(∑ i ∈ range N, row J w N i*(w-row J w N i)) =
      2*mass J (N*w)*(N*w-mass J (N*w)) := by
  have b (i : ℕ) : row J w N i ≤ w := by
    have h : row J w N i ≤ ∑ _ ∈ range w, (1:ℕ) := by
      unfold row cell bit
      apply sum_le_sum
      intro j _
      split <;> omega
    simpa using h
  have m : mass J (N*w) = ∑ i ∈ range N, row J w N i := by
    unfold mass row cell
    rw [blocks]
    simp only [Nat.add_assoc]
  have e : N*w-mass J (N*w) = ∑ i ∈ range N, (w-row J w N i) := by
    rw [m]
    have t : (∑ i ∈ range N, row J w N i)+(∑ i ∈ range N, (w-row J w N i))=N*w := by
      rw [←sum_add_distrib]
      simp only [Nat.add_sub_of_le (b _),sum_const,card_range,smul_eq_mul]
    omega
  rw [e,m]
  exact GridSpread.split N w _ b

theorem bounds (g : FuseTime.Ready a) (k : FuseWarm.K a+51 ≤ R)
    (p : 0<R) (z : 0<B) (d : w ≤ 2^(R*R)) (l : 32*2^(steps B R) ≤ N*w) (J : ℕ) :
    let S := spread N (row J w N)
    let F := mass J (N*w)
    S ≤ 2*F*(N*w-F) ∧ B*(2*F*(N*w-F)) ≤ B*S+1028*(N*w)^2 := by
  dsimp only
  rw [←balance]
  refine ⟨by omega,?_⟩
  linarith only [Nat.mul_le_mul_left N (internal g k p z d l J)]

theorem specialize : ∃ L : ℕ, ∀ B r N : ℕ, 2 ≤ B → L ≤ r →
    GridColumn.size (B*r) ≤ N →
    let J := TimedClock.limit (N*W r)
    let S := spread N (freq r N)
    let F := mass J (N*W r)
    S ≤ 2*F*(N*W r-F) ∧ B*(2*F*(N*W r-F)) ≤ B*S+1028*(N*W r)^2 := by
  obtain ⟨a,g⟩ := FuseTime.ready
  obtain ⟨u,h⟩ := exists_nat_gt (FuseWarm.K a+51)
  refine ⟨u+5,?_⟩
  intro B r N z p l
  have k := h.le.trans (Nat.cast_le.mpr (show u ≤ r by omega))
  have f : 32*2^(steps B r) ≤ N*W r := by
    have q : r ≤ B*r := Nat.le_mul_of_pos_left _ (by omega)
    have y : 2^(steps B r) ≤ N := by
      apply le_trans _ l
      apply Nat.pow_le_pow_right (by decide : 0<2)
      unfold steps FuseWarm.clock
      have := Nat.mul_self_le_mul_self q
      omega
    rw [mul_comm 32]
    exact Nat.mul_le_mul y (Nat.pow_le_pow_right (by decide : 0<2)
      (show 5 ≤ r*r by nlinarith))
  have eq : freq r N = row (TimedClock.limit (N*W r)) (W r) N := by
    funext i
    unfold freq GridMoment.samples GridVisit.hits row cell bit GridColumn.entry W
    apply sum_congr rfl
    intro j _
    rw [show j+2^(r*r)*(N+i) = N*2^(r*r)+i*2^(r*r)+j by ring]
  rw [eq]
  exact bounds g k (by omega) (by omega) le_rfl f _
#print axioms specialize
end
end TimedVariance
