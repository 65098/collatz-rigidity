import SieveRows
namespace Q2Audit
open RankAudit RankAudit.Clock Finset
open scoped Classical
noncomputable section
theorem fiberInterval {Y X b d t z : ℕ} (ht : 0 < t) :
    ∃ l M, fiber Y X b d t z = Ico l (l+M) := by
  have lift (k : ℕ) :
      valid Y X b d t (z+2^(t+1)*k) ↔
      z+2^(t+1)*k ≤ X ∧ z%2=1 ∧ b ≤ clock z t ∧ clock z t ≤ d ∧
      Y ≤ run z t + 3^clock z t*(2*k) ∧ run z t + 3^clock z t*(2*k) < 2*Y ∧
      run z t % 2 = 1 ∧ ¬3 ∣ run z t := by
    have h := lift_run t z (2*k)
    rw [← mul_assoc,← pow_succ] at h
    have parity := (advance z t k).2
    have ee : (run z t + 3^clock z t*(2*k)) % 2 = run z t % 2 := by
      rw [mul_left_comm];omega
    simp only [valid,shell,mem_filter,mem_Ico,parity,h.1,h.2,ee]
    by_cases o : z%2=1
    · have cp : 0 < clock z t := by
        cases t with
        | zero => omega
        | succ t => rw [clock,o];omega
      have dv : 3 ∣ 3^clock z t*(2*k) :=
        dvd_mul_of_dvd_left (dvd_pow_self 3 cp.ne') _
      rw [Nat.dvd_add_left dv]
      tauto
    · simp [o]
  let A := fiber Y X b d t z
  by_cases h : A.Nonempty
  · let l := A.min' h
    let u := A.max' h
    have low : l ∈ A := min'_mem _ _
    have high : u ∈ A := max'_mem _ _
    have le : l ≤ u := le_max' _ _ low
    refine ⟨l,u+1-l,?_⟩
    rw [Nat.add_sub_of_le (by omega : l ≤ u+1)]
    ext k
    rw [mem_Ico]
    constructor
    · intro hk
      exact ⟨min'_le _ _ hk,Nat.lt_succ_of_le (le_max' _ _ hk)⟩
    · rintro ⟨lk,ku⟩
      have ku' := Nat.le_of_lt_succ ku
      have a := (lift l).mp (memFiber.mp low)
      have c := (lift u).mp (memFiber.mp high)
      rw [memFiber,lift]
      obtain ⟨_,o,f,g,j,_,r,s⟩ := a
      obtain ⟨m,_,_,_,_,n,_⟩ := c
      refine ⟨?_,o,f,g,?_,?_,r,s⟩
      · exact le_trans (by gcongr) m
      · exact j.trans (by gcongr)
      · exact lt_of_le_of_lt (by gcongr) n
  · exact ⟨0,0,by simp [show fiber Y X b d t z = ∅ from not_nonempty_iff_eq_empty.mp h]⟩

def charge (P : ℕ) (L : ℝ) (x : ℕ) : ℝ :=
  if small P x then L else 0

theorem runLower {x Y X b d t : ℕ} (hy : 2 * 3^d * 3^d < Y) (h : valid Y X b d t x) :
    Real.log Y - Real.log (2*3^d : ℕ) ≤ Real.log x := by
  have yd : Y ≤ run x t := (mem_Ico.mp (mem_filter.mp h.2.2.2.2).1).1
  have l := (boundsRun x t).2
  have v : 3^clock x t ≤ 3^d := Nat.pow_le_pow_right (by decide) h.2.2.2.1
  have yy : 2 * 3^d ≤ Y := by
    have : 1 ≤ 3^d := Nat.one_le_pow _ _ (by decide)
    nlinarith
  have e : Y ≤ (2*3^d)*x := by
    have hh := l.trans (Nat.mul_le_mul_right (x+2^t) v)
    have a := Nat.mul_le_mul_left (2^t) yd
    have z := Nat.mul_le_mul_left 2 (a.trans ((Nat.le_add_right _ _).trans hh))
    have ad : 1 ≤ 2^t := Nat.one_le_pow _ _ (by decide)
    nlinarith [Nat.mul_le_mul_left (2^t) yy,Nat.mul_le_mul_right Y ad]
  have yp : 0 < Y := by omega
  have xp : 0 < x := by have := h.2.1; omega
  rw [sub_le_iff_le_add,add_comm,← Real.log_mul (by positivity) (by positivity)]
  exact Real.log_le_log (by positivity) (by exact_mod_cast e)

def floorLog (Y d : ℕ) := Real.log Y - Real.log (2*3^d : ℕ)

theorem fiberBill {Y X b d t z P : ℕ} (ht : 0 < t) (hy : 2 * 3^d * 3^d < Y)
    (hp : 0 < P) (xp : 0 < X) :
    (∑ k ∈ fiber Y X b d t z, charge P (floorLog Y d) (z+2^(t+1)*k)) ≤
    (∑ _k ∈ fiber Y X b d t z, 4 * Real.log P) + ((P:ℝ)+1)*Real.log X := by
  obtain ⟨l,M,eq⟩ := fiberInterval (Y:=Y) (X:=X) (b:=b) (d:=d) (z:=z) ht
  rw [eq,sum_Ico_eq_sum_range,sum_Ico_eq_sum_range,Nat.add_sub_cancel_left]
  by_cases zero : M = 0
  · have h : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast xp)
    simp only [zero,range_zero,sum_empty,zero_add]
    positivity
  let c := z+2^(t+1)*l
  have h (i : ℕ) (hi : i < M) : valid Y X b d t (c+2^(t+1)*i) := by
    unfold c
    rw [add_assoc,← mul_add,← memFiber,eq,mem_Ico]
    omega
  have cp : 0 < c := by have := (h 0 (by omega)).2.1; simp at this; omega
  have sm := smoothBound hp cp xp (fun i hi => (h i hi).1)
    (fun i hi => by have := (h i hi).2.1; omega)
    (fun i hi => runLower hy (h i hi))
  simp only [charge,mul_add,← add_assoc]
  rw [← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,card_range]
  convert sm using 1
  ring
end
end Q2Audit
#print axioms Q2Audit.fiberBill
