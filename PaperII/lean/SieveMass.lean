import SieveParity
namespace Q2Audit
open RankAudit RankAudit.Clock Finset
open scoped Classical
noncomputable section

theorem stepUnit {x : ℕ} (h : ¬3 ∣ x) : ¬3 ∣ step x := by
  unfold step
  split <;> omega

theorem runUnit {x t : ℕ} (o : x%2=1) : ¬3 ∣ run x (t+1) := by
  induction t with
  | zero => simp [run,step,o];omega
  | succ t ih =>
    rw [show run x (t+1+1) = step (run x (t+1)) by simp [run,Function.iterate_succ_apply']]
    exact stepUnit ih

theorem manyInFiber {Y X b n z : ℕ} (hb : b ≤ n+1)
    (hy : 12 * 3^(n+1) ≤ Y)
    (hx : 2^(2*(n+1))*Y ≤ 3^(n+1)*(X+1)) (hz : z ∈ oddCodes (2*n) n) :
    Y/(4*3^(n+1)) ≤ (fiber Y X b (n+1) (2*n+1) z).card := by
  obtain ⟨hz,oz⟩ := mem_filter.mp hz
  obtain ⟨sz,c,o⟩ := mem_filter.mp hz
  let t := 2*n+1
  let A := 3^(n+1)
  have za : z < 2^(t+1) := mem_range.mp sz
  have u : run z t ≤ 3*A := by
    have e := (boundsRun z t).2
    rw [show clock z t = n+1 from c] at e
    rw [pow_succ] at za
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2^t)
    unfold A
    nlinarith [Nat.mul_le_mul_left (3^(n+1)) za.le, Nat.zero_le (3^(n+1))]
  let l := Y/(2*A)+1
  let M := Y/(4*A)
  suffices inc : Ico l (l+M) ⊆ fiber Y X b (n+1) t z by
    have q := card_le_card inc
    rw [Nat.card_Ico,Nat.add_sub_cancel_left] at q
    exact q
  intro k hk
  obtain ⟨p,q⟩ := mem_Ico.mp hk
  have ap : 0 < A := by unfold A; positivity
  have yl : Y ≤ 2*A*k := by
    exact (Nat.lt_mul_div_succ Y (show 0 < 2*A by positivity)).le.trans
      (Nat.mul_le_mul_left _ p)
  have yu : run z t + A*(2*k) < 2*Y := by
    have f : 2*A*l ≤ Y + 2*A := by
      unfold l
      rw [mul_add,mul_one]
      exact Nat.add_le_add_right (Nat.mul_div_le Y (2*A)) _
    have g : 4*A*M ≤ Y := Nat.mul_div_le _ _
    change 12*A ≤ Y at hy
    nlinarith [Nat.mul_lt_mul_of_pos_left q ap]
  have e := lift_run t z (2*k)
  rw [← mul_assoc,← pow_succ,show clock z t = n+1 from c] at e
  let x := z+2^(t+1)*k
  have ox : x%2=1 := (advance z t k).2.trans oz
  have lt : run x t < 2*Y := by rw [show run x t = _ from e.1];exact yu
  have xbound : x ≤ X := by
    have lower := (boundsRun x t).1
    rw [show clock x t = n+1 from e.2] at lower
    apply Nat.le_of_lt_succ
    apply Nat.lt_of_mul_lt_mul_left (a:=3^(n+1))
    apply lt_of_le_of_lt lower
    apply lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left lt (by positivity : 0 < 2^t))
    rw [← mul_assoc,← pow_succ,show t+1 = 2*(n+1) by unfold t;omega]
    exact hx
  apply memFiber.mpr
  refine ⟨xbound,ox,hb.trans_eq e.2.symm,e.2.le,mem_filter.mpr
    ⟨mem_Ico.mpr ⟨?_,lt⟩,?_,runUnit ox⟩⟩
  · rw [e.1]
    change Y ≤ run z t + A*(2*k)
    nlinarith
  · rw [e.1,mul_left_comm (3^_)]
    change run z t % 2 = 1 at o
    change (run z t + 2*_)%2=1
    omega

theorem massLower {Y X b n : ℕ} (hb : b ≤ n+1)
    (hy : 2*3^(n+1)*3^(n+1) < Y) (hl : 12 * 3^(n+1) ≤ Y)
    (hx : 2^(2*(n+1))*Y ≤ 3^(n+1)*(X+1)) (cap : X ≤ Y*2^(n+1)) :
    (n.centralBinom:ℝ) * ((Y/(4*3^(n+1)):ℕ):ℝ) ≤ (shell Y X b (n+1)).mass := by
  have count : n.centralBinom ≤ (oddCodes (2*n) n).card := by
    rw [oddCount,Nat.centralBinom_eq_two_mul_choose]
    exact codesLower _ _
  have g := shellSum (b:=b) hy cap (fun _ => (1:ℝ))
  have mass : (shell Y X b (n+1)).mass =
      ∑ t ∈ range (3*(n+1)+2), ∑ _x ∈ lines Y X b (n+1) t, (1:ℝ) := by
    rw [g]
    simp [Window.mass,Window.n,shell]
  rw [mass]
  apply le_trans _ (single_le_sum (f := fun t => ∑ _x ∈ lines Y X b (n+1) t, (1:ℝ))
    (fun _ _ => by positivity) (show 2*n+1 ∈ range (3*(n+1)+2) by rw [mem_range];omega))
  dsimp only
  rw [← splitLine Y X b (n+1) (2*n+1) (fun _ => (1:ℝ))]
  let M := Y/(4*3^(n+1))
  calc
    _ ≤ ((oddCodes (2*n) n).card:ℝ) * M := by gcongr
    _ = ∑ _z ∈ oddCodes (2*n) n, (M:ℝ) := by simp
    _ ≤ ∑ z ∈ oddCodes (2*n) n, ∑ _k ∈ fiber Y X b (n+1) (2*n+1) z, (1:ℝ) := by
      refine sum_le_sum fun z hz => ?_
      simp only [sum_const,nsmul_eq_mul,mul_one]
      exact_mod_cast manyInFiber hb hl hx hz
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro z hz
        exact (mem_filter.mp (mem_filter.mp hz).1).1
      · intros; positivity
end
end Q2Audit
#print axioms Q2Audit.massLower
