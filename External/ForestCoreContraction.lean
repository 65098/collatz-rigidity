import ForestCoreSlope
import ForestCoreGap
import ForestCoreGrid

namespace ForestCoreContraction
open GuardDualOrder GuardDualTable GuardDualStrip ForestGateFamily GateTest Finset Filter
open ForestDualGate GuardDualSync ForestCoreMatrix
variable {n : ℕ} {S : Finset ℕ} {D : ℕ → Data n}

/-- Compare arbitrary arms at two different heights along the same ordered pair of rows. -/
theorem across (a : 2^128≤n) (g : Grid S D) {i r : ℕ} (u : i∈S) (v : r∈S)
    (xy : low (D i)≤low (D r)) {j k : Fin (n+1)} (gap : (D r).h k+3≤(D r).h j) :
    2^((D r).h j-(D r).h k-3) *
      (max ((D r).z j-(D i).z j) ((D r).v j-(D i).v j)-1) ≤
      min ((D r).z k-(D i).z k) ((D r).v k-(D i).v k)+1 := by
  have ok := g.1.1 r v
  have l := ForestCoreSlope.left a ok k
  have t := ForestCoreSlope.right a ok k
  have h := ForestCoreSlope.left a ok j
  have w := ForestCoreSlope.right a ok j
  obtain ⟨aj,bj⟩ := representation g u v j
  obtain ⟨cj,dj⟩ := representation g v v j
  obtain ⟨ak,bk⟩ := representation g u v k
  obtain ⟨ck,dk⟩ := representation g v v k
  rw [aj,bj,cj,dj,ak,bk,ck,dk]
  unfold Z V
  simp only [Nat.add_assoc]
  let F := D r
  have zz := ForestCoreGap.shrink (u:=add F j) (v:=add F k) (r:=L F j) (s:=L F k) xy l.1 h.2 gap
  have vz := ForestCoreGap.shrink (u:=add F j+1) (v:=add F k) (r:=R F j) (s:=L F k) xy l.1 w.2 gap
  have zv := ForestCoreGap.shrink (u:=add F j) (v:=add F k+1) (r:=L F j) (s:=R F k) xy t.1 h.2 gap
  have vv := ForestCoreGap.shrink (u:=add F j+1) (v:=add F k+1) (r:=R F j) (s:=R F k) xy t.1 w.2 gap
  unfold F at zz vz zv vv
  rcases le_total (Z (D r) j (low (D r))-Z (D r) j (low (D i)))
        (V (D r) j (low (D r))-V (D r) j (low (D i))) with e|e
  · unfold Z V at e
    simp only [Nat.add_assoc] at e
    rw [max_eq_right e]
    omega
  · unfold Z V at e
    simp only [Nat.add_assoc] at e
    rw [max_eq_left e]
    omega

theorem bound (a : 2^128≤n) (g : Grid S D) (size : 3≤S.card)
    {b : ℕ} (w : b∈S) {j k : Fin (n+1)} (gap : (D b).h k+3≤(D b).h j) :
    2^((D b).h j-(D b).h k-3)*(S.card-2) ≤ 2^height n+1 := by
  have ne := card_pos.mp (by omega : 0<S.card)
  obtain ⟨i,u,l⟩ := exists_min_image S (fun q => low (D q)) ne
  obtain ⟨r,v,h⟩ := exists_max_image S (fun q => low (D q)) ne
  have ord {x y : ℕ} (p : x∈S) (q : y∈S) (e : low (D x)≤low (D y)) :
      (D x).z j ≤ (D y).z j := by
    by_cases f : x=y
    · exact f ▸ le_rfl
    exact (strict g p q f e j).1.le
  have c : S.card ≤ (Icc ((D i).z j) ((D r).z j)).card :=
    card_le_card_of_injOn (fun x => (D x).z j)
      (fun x p => mem_Icc.mpr ⟨ord u p (l x p),ord p v (h x p)⟩)
      (ForestCoreSync.matching g.1 j k).1
  rw [Nat.card_Icc] at c
  rw [(g.1.2.1 b w r v j).1,(g.1.2.1 b w r v k).1] at gap ⊢
  have z := across a g u v (l r v) gap
  have y := ((g.1.1 r v).2 k).2.2.1.2.1
  exact (Nat.mul_le_mul_left _ (by omega : S.card-2 ≤
    max ((D r).z j-(D i).z j) ((D r).v j-(D i).v j)-1)).trans (z.trans (by omega))

open ForestGateUniversal in
theorem compatible {h k : ℕ} (u : InBlock h n) (v : InBlock k n) :
    let s := 2^(height n-(h-k))
    2^bits n < (s+1)*2^(extraFee n+fee n) ∧
      2^(h-k-3)*(s-2) ≤ 2^height n+1 := by
  intro s
  have d : h-k ≤ GuardPackShape.width n := by
    unfold GuardPackShape.width GuardPackShape.base
    have a := u.2
    have b := v.1
    omega
  constructor
  · apply lt_of_le_of_lt _ (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self s) (Nat.two_pow_pos _))
    unfold s
    rw [← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    unfold bits IslandPortGateNormal.lower extraFee
    omega
  by_cases e : h-k ≤ height n
  · apply (Nat.mul_le_mul_left _ (Nat.sub_le s 2)).trans
    unfold s
    rw [← pow_add]
    exact (Nat.pow_le_pow_right (by decide : 0<2) (by omega :
      h-k-3+(height n-(h-k)) ≤ height n)).trans (Nat.le_succ _)
  simp [s,Nat.sub_eq_zero_of_le (le_of_not_ge e)]

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestCoreContraction.compatible, #[`GuardDualStrip.extraFee, `ForestDualGate.bits, `Nat.pow_le_pow_right]),
      (`ForestCoreContraction.across, #[`ForestCoreSlope.left, `ForestCoreSlope.right,
        `GuardDualOrder.representation, `ForestCoreGap.shrink]),
      (`ForestCoreContraction.bound, #[`ForestCoreContraction.across, `ForestCoreSync.matching,
        `GuardDualOrder.strict, `Finset.card_le_card_of_injOn])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end ForestCoreContraction
