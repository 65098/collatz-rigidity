import TimedMean
namespace TimedShift
open Finset Classical CrossScale FuseWarm GridVisit
noncomputable section
variable {x y t J N c R B D a : ℕ}

def different (t x y : ℕ) : ℕ := if run x t = run y t then 0 else 1

theorem early (h : 32*2^t ≤ x) {i : ℕ} (p : i ≤ t) : 32 ≤ run x i := by
  have l : 32*2^i ≤ x := (Nat.mul_le_mul_left 32
    (Nat.pow_le_pow_right (by decide) p)).trans h
  suffices ∀ k, k*2^i ≤ x → k ≤ run x i from this 32 l
  clear l h p
  induction i with
  | zero => simp [run]
  | succ i ih =>
    intro k v
    rw [pow_succ,←mul_assoc,mul_right_comm] at v
    have := ih (k*2) v
    rw [run];unfold T;split <;> omega

theorem move (p : 32*2^t ≤ x) (e : run x t = run y t) (h : visits 32 J x) :
    visits 32 J y := by
  obtain ⟨i,l,a,b⟩ := h
  have g : t ≤ i := by
    by_contra! v
    exact b.not_ge (early p v.le)
  have q := CrossScale.nested e (i-t)
  rw [Nat.add_sub_of_le g] at q
  exact ⟨i,l,by rw [←q];exact a,by rw [←q];exact b⟩

theorem period (l : D%2=1) (t x c : ℕ) :
    (↑(∑ i ∈ range (2^t), different t (x+D*i) (x+D*i+c)):ℝ) ≤
      2^t*FuseLimit.miss t (0,c) := by
  have g := FuseCount.count t (0,c) (fun i => x+D*i) (fun i => x+D*i+c)
    ⟨x,D,l,fun _ => rfl⟩ ⟨x+c,D,l,fun i => by dsimp only;omega⟩
    (by intro i;simp [FuseStep.link])
  simpa [different,FuseCount.fail] using g

def errors (t x D N c : ℕ) := ∑ i ∈ range N, different t (x+D*i) (x+D*i+c)

theorem full (l : D%2=1) (x c t m : ℕ) :
    (errors t x D (m*2^t) c : ℝ) ≤ (m:ℝ)*2^t*FuseLimit.miss t (0,c) := by
  unfold errors
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul,sum_range_add,Nat.cast_add,Nat.cast_succ,add_mul,add_mul,one_mul]
    apply add_le_add ih
    simp only [mul_add D,←Nat.add_assoc]
    exact period l _ _ _

def steps (B R : ℕ) := clock (B*R) R

theorem cost (l : D%2=1) (u : FuseTime.Ready a) (p : 0<R) (k : K a+51 ≤ R)
    (z : 0<B) (v : c ≤ 2^(R*R)) (n : 2^(steps B R) ≤ N) (x : ℕ) :
    B*errors (steps B R) x D N c ≤ 514*N := by
  let t := steps B R
  let m := N/2^t+1
  have lo : N ≤ m*2^t := by
    unfold m
    rw [Nat.succ_mul]
    have e := Nat.mod_add_div N (2^t)
    have y := Nat.mod_lt N (Nat.two_pow_pos t)
    rw [mul_comm (2^t)] at e
    omega
  have hi : m*2^t ≤ 2*N := by
    unfold m
    rw [Nat.succ_mul,two_mul]
    exact Nat.add_le_add (Nat.div_mul_le_self ..) n
  have g : errors t x D N c ≤ errors t x D (m*2^t) c :=
    sum_le_sum_of_subset_of_nonneg (range_mono lo) (by intros;omega)
  have h := (Nat.cast_le.mpr g).trans (full l x c t m)
  have b : ((B*R:ℕ):ℝ)*FuseLimit.miss t (0,c) ≤ 257*R :=
    (wide u (Nat.mul_pos z p) (Nat.zero_le _) v).trans (by unfold price;linarith)
  have e : (m:ℝ)*2^t ≤ 2*N := by exact_mod_cast hi
  have w := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) (B*R))
  rw [mul_left_comm _ ((m:ℝ)*2^t)] at w
  have f := w.trans (mul_le_mul e b (mul_nonneg (by positivity) (FuseLimit.pos ..)) (by positivity))
  have r : B*R*errors t x D N c ≤ 2*N*(257*R) := by exact_mod_cast f
  apply Nat.le_of_mul_le_mul_right _ p
  rw [mul_right_comm B]
  exact r.trans (by apply le_of_eq;ring)
#print axioms cost
end
end TimedShift
