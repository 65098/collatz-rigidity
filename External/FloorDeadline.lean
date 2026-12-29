import FloorRestart

/-! Finite-horizon noncrossing. No eventual descent is assumed. -/
namespace FloorDeadline
open Finset Clock24 CrossScale Q3ShellCount UnitWord
noncomputable section
variable {h k z t b : ℕ} {Z A : Finset ℕ}

def stays (k h b : ℕ) : Prop := ∀ j ≤ 10*h, 2^k ≤ run b j

theorem upper (o : b%2=1) (p : FloorWord.peak b t) : run b t ≤ b+2 := by
  obtain ⟨e,r⟩ := FloorWord.recover o t
  have q := FloorWord.slowWord o p
  have m := RecordAntichain.tight r q
  rw [e] at m
  have u := UnitWord.shrink (final_slow q)
  rw [pow_zero,mul_one] at u
  have v := u.trans (pow_le_one₀ (by norm_num) (by norm_num))
  have a : (run b t:ℝ) ≤ b+2 := by
    linarith only [m,mul_le_mul_of_nonneg_right v (Nat.cast_nonneg (α:=ℝ) b)]
  exact_mod_cast a

theorem cut (a : 3≤k) (l : k≤h) (m : b ∈ box h) (o : b%2=1) (s : stays k h b) :
    ∃ t, FloorWord.peak b t ∧ 2^k ≤ run b t ∧
      ∀ j ≤ (run b t).log2, 10*j ≤ 19*odds (run b t) j := by
  obtain ⟨t,v,p,r⟩ := FloorRestart.peak b (10*h)
  have u := s t v
  have b₁ := (mem_Ico.mp m).2
  have f : 4 ≤ 2^k := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 2≤k)
  have c := FloorWord.clock (f.trans u) o rfl p (by rwa [←pow_succ'])
  have e : run b t < 2^(h+2) := by
    have g := upper o p
    have j : 2 ≤ 2^(h+1) := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 1≤h+1)
    rw [show h+2=h+1+1 by omega,pow_succ]
    omega
  have d := (Nat.log2_lt (show run b t ≠ 0 by omega)).mpr e
  exact ⟨t,p,u,fun j hj => r j (by omega)⟩

theorem sum (q : ∀ z ∈ Z, 2^k ≤ z ∧ ∀ j ≤ z.log2, 10*j ≤ 19*odds z j) :
    (∑ z ∈ Z, (1:ℝ)/z) ≤ 1000*(999/1000:ℝ)^k := by
  have h := RecordDyadic.sum (A:=Z) (K:=k) (d:=1) (C:=1) id
    (by norm_num : (0:ℝ) ≤ 999/1000) (by norm_num) (by decide) (by norm_num)
    (fun z hz => by simpa using (q z hz).1) (by
      intro L B b w
      have l := RecordShell.long (le_refl L) (show B ⊆ box L from fun z hz => w z hz)
        (fun z hz => (q z (b hz)).2 L ((Nat.le_log2
          ((Nat.two_pow_pos L).trans_le (mem_Ico.mp (w z hz)).1).ne').mpr
            (mem_Ico.mp (w z hz)).1))
      simp only [id_eq, Nat.div_one,one_mul]
      apply le_trans (b:=∑ _z ∈ B, (1:ℝ)/2^L)
      · exact sum_le_sum fun z hz => one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast (mem_Ico.mp (w z hz)).1)
      rw [sum_const,nsmul_eq_mul,←mul_div_assoc,mul_one,div_le_iff₀ (by positivity),mul_comm]
      exact l)
  apply h.trans
  norm_num
  exact le_of_eq (by ring)

theorem bound (a : 3≤k) (l : k≤h) (b : ∀ x ∈ A, x ∈ box h ∧ x%2=1 ∧ x%3≠0 ∧ stays k h x) :
    (A.card:ℝ) ≤ (100*(ShellSharp.rate/2)^k +
      32000*RecordAntichain.C*k*(999/1000:ℝ)^k)*2^h := by
  have pick (x) (hx : x ∈ A) := cut a l (b x hx).1 (b x hx).2.1 (b x hx).2.2.2
  choose! t v using pick
  let f := fun x => run x (t x)
  let E := A.image f
  have u (z) (hz : z ∈ E) : 2^k ≤ z ∧ ∀ j ≤ z.log2, 10*j ≤ 19*odds z j := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact (v x hx).2
  have g : 4 ≤ 2^k := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 2≤k)
  have e := FloorReturn.total (A:=A) (t:=t) (h:=h) (u:=k) (Z:=E) (by omega)
    (fun z hz => g.trans (u z hz).1) (fun x hx =>
      ⟨(b x hx).1,(b x hx).2.1,(b x hx).2.2.1,mem_image_of_mem f hx,(v x hx).1⟩)
  have pc := RecordAntichain.C_pos
  have m := mul_le_mul_of_nonneg_left (sum u)
    (by positivity : (0:ℝ) ≤ 32*RecordAntichain.C*k)
  apply e.trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  linarith only [m]

#print axioms upper
#print axioms cut
#print axioms sum
#print axioms bound
end
end FloorDeadline
