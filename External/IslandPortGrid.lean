-- Lean 4.30.0-rc2. A common real lattice for all variable clocks in one window.
import IslandPortSpread
namespace IslandPortGrid
open IslandPortAverage IslandPortShear CrossScale Clock24 IslandRestart
noncomputable section

theorem scaleUp {D x t a i : ℕ} (l : i≤t) (p : odds x t≤a) :
    ∃ z : ℕ, (err x D t+(x:ℝ)/2^D)*(3^a*2^D/2^i)=(z:ℝ) := by
  refine ⟨2^(t-i)*run x t*3^(a-odds x t),?_⟩
  unfold err OddCharge.top OddCharge.base
  push_cast
  field_simp
  rw [show (3:ℝ)^a=3^(a-odds x t)*3^odds x t by rw [← pow_add,Nat.sub_add_cancel p],
      show (2:ℝ)^t=2^(t-i)*2^i by rw [← pow_add,Nat.sub_add_cancel l]]
  ring

theorem grid {D x j k a i : ℕ} (l : i≤min j k) (p : odds x j≤a) (q : odds (x+1) k≤a) :
    ∃ z : ℤ, (skew x D j k+1/2^D)*(3^a*2^D/2^i)=(z:ℝ) := by
  obtain ⟨m,u⟩ := scaleUp (D:=D) (show i≤j by omega) p
  obtain ⟨n,v⟩ := scaleUp (D:=D) (show i≤k by omega) q
  refine ⟨(n:ℤ)-m,?_⟩
  push_cast at v ⊢
  unfold skew
  rw [← v,← u];ring

theorem exact {D x X j k J K i L : ℕ} (s : First D x j) (t : First D (x+1) k)
    (u : First D X J) (v : First D (X+1) K)
    (l : i≤min j k) (r : i≤min J K) (b : max j k ≤ i+L) (c : max J K ≤ i+L)
    (e : |skew x D j k-skew X D J K|<1/2^L) :
    skew x D j k=skew X D J K := by
  let a := max (max (odds x j) (odds (x+1) k)) (max (odds X J) (odds (X+1) K))
  have w : 3^a*2^D≤2^(i+L) := by
    have f {y h : ℕ} (p : First D y h) (m : h ≤ i+L) :
        3^odds y h*2^D≤2^(i+L) := p.1.trans (Nat.pow_le_pow_right (by decide) m)
    have h₁ := f s (by omega)
    have h₂ := f t (by omega)
    have h₃ := f u (by omega)
    have h₄ := f v (by omega)
    unfold a
    simp only [max_def];split_ifs <;> assumption
  let R := (3:ℝ)^a*2^D/2^i
  have p : 0<R := by unfold R;positivity
  have z : R≤2^L := by
    unfold R;rw [div_le_iff₀ (by positivity),← pow_add,add_comm L i];exact_mod_cast w
  obtain ⟨m,M⟩ := grid (D:=D) (x:=x) (a:=a) l (by unfold a;omega) (by unfold a;omega)
  obtain ⟨n,N⟩ := grid (D:=D) (x:=X) (a:=a) r (by unfold a;omega) (by unfold a;omega)
  have E : (skew x D j k-skew X D J K)*R=(m:ℝ)-n := by
    rw [← M,← N];unfold R;ring
  have h : |(m:ℝ)-n|<1 := by
    rw [← E,abs_mul,abs_of_pos p]
    exact (mul_lt_mul_of_pos_right e p).trans_le
      (by rw [one_div,inv_mul_le_iff₀ (by positivity),mul_one];exact z)
  have y : |m-n|<1 := by exact_mod_cast h
  rw [abs_lt] at y
  have eq : m=n := by omega
  rw [eq,sub_self] at E
  exact sub_eq_zero.mp ((mul_eq_zero.mp E).resolve_right p.ne')

#print axioms exact
end
end IslandPortGrid
