import RecordBound

/-! A virtual root absorbs a uniform deficit on every inverse prefix. -/
namespace CapVirtual
open Finset UnitWord UnitBudgetWords StreamEdge
noncomputable section

theorem root (n y e : ℕ) :
    ∃ u x : ℕ, u%2=1 ∧ ¬3 ∣ u ∧ 2^e*u=3*x+1 ∧ x ≡ y [MOD 3^n] := by
  have cop : 2^e%3 ≠ 0 := by
    intro h
    exact (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero h))
  obtain ⟨t,p,_,g⟩ := UnitCylinder.cover n y (2^e) cop
  let u := 2^t + 3^(n+1)
  have a : u%2=1 := by
    have : 2 ∣ 2^t := dvd_pow_self 2 (by omega)
    have : 3^(n+1)%2=1 := by rw [Nat.pow_mod]; simp
    unfold u
    omega
  have b : 2^e*u ≡ 1+3*y [MOD 3^(n+1)] := by
    unfold u
    rw [mul_add,mul_comm (2^e) (2^t)]
    apply Nat.ModEq.trans _ g
    exact Nat.add_mul_mod_self_right _ _ _
  have c := b.of_dvd (dvd_pow_self 3 (Nat.succ_ne_zero n))
  change _ % 3 = _ % 3 at c
  let x := (2^e*u-1)/3
  have q : 2^e*u=1+3*x := by unfold x; omega
  refine ⟨u,x,a,?_,by omega,?_⟩
  · intro h
    have := dvd_mul_of_dvd_right h (2^e)
    omega
  rw [q,pow_succ' 3] at b
  exact Nat.ModEq.mul_left_cancel' (by decide : 3 ≠ 0) (Nat.ModEq.add_left_cancel' 1 b)

theorem leading {w : List ℕ} {B : ℕ} (a : slow B w) : slow 0 ((B+2)::w) := by
  intro j hj
  cases j with
  | zero => simp
  | succ j =>
    rw [List.length_cons] at hj
    have b := a j (by omega)
    rw [List.take_succ_cons,List.sum_cons]
    omega

theorem bound {A : Finset (List ℕ)} {B n : ℕ}
    (p : ∀ w ∈ A, w.length=n ∧ (∀ d ∈ w, 0<d) ∧ slow B w) (y : ℕ) :
    op A (rho 0) y ≤ RecordBound.C * 2^(B+2)/3 := by
  let e := B+2
  obtain ⟨u,x,_,_,g,h⟩ := root n y e
  have r : Function.Periodic (op A (rho 0)) (3^n) := by
    simpa only [zero_add] using sum_period (A:=A) (i:=n)
      (fun w hw => ⟨(p w hw).1,(p w hw).2.1⟩) (rho_period 0)
  have same : op A (rho 0) x = op A (rho 0) y :=
    (r.map_mod_nat x).symm.trans ((congrArg (op A (rho 0)) h).trans (r.map_mod_nat y))
  have t := RecordBound.bound (A:=A.image (List.cons e)) (i:=n+1) (by
    intro v hv
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hv
    obtain ⟨l,m,d⟩ := p w hw
    exact ⟨by simp [l],fun a ha => (List.mem_cons.mp ha).elim
      (fun q => by unfold e at q; omega) (m a),leading d⟩) u
  have b : 3/(2:ℝ)^e * op A (rho 0) x ≤ RecordBound.C := by
    rw [op,sum_image (by intro v _ w _ k;exact (List.cons.inj k).2)] at t
    rw [op,mul_sum]
    refine le_trans (le_of_eq (sum_congr rfl ?_)) t
    intro w _
    rw [kernel_cons,kernel_single (by unfold e;omega : 0<e),g,if_pos (by omega),
      show (3*x+1-1)/3=x by omega]
  rw [same,div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at b
  rw [le_div_iff₀ (by norm_num),mul_comm]
  exact b

theorem positive {w : List ℕ} {y : ℕ} (p : legal y w) : ∀ a ∈ w, 0<a := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w a ih =>
    have h := (step p).1
    simp only [legal,List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
      List.cons_append,Competition.WordClock.valid] at p
    intro d hd
    rcases List.mem_append.mp hd with u|u
    · exact ih h d u
    rw [List.mem_singleton.mp u]
    exact p.1

theorem mass {A : Finset (List ℕ)} {B n y : ℕ}
    (h : ∀ w ∈ A, legal y w ∧ w.length=n ∧ slow B w) :
    (∑ w ∈ A, factor n w.sum) ≤ RecordBound.C * 2^(B+2)/3 := by
  refine le_trans ?_ (bound (A:=A) (n:=n) (B:=B) (by
    intro w hw
    obtain ⟨p,l,s⟩ := h w hw
    exact ⟨l,positive p,s⟩) y)
  apply le_of_eq
  apply sum_congr rfl
  intro w hw
  rw [kernel,if_pos (h w hw).1,PeriodPath.init,mul_one,(h w hw).2.1]

#print axioms bound
#print axioms mass
#print axioms root
end
end CapVirtual
