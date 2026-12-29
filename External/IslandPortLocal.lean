-- Lean 4.30.0-rc2. Conditional lattice and lock of the final L bits.
import IslandPortGrid
namespace IslandPortLocal
open IslandPortGrid IslandPortAverage IslandPortShear IslandPortSplit IslandPortLock
open IslandRestart CrossScale Clock24
noncomputable section

theorem diff {D x X j J a i : ℕ} (q : x%2^i=X%2^i) (s : First D x j) (t : First D X J)
    (p : odds x j≤a) (r : odds X J≤a) :
    ∃ z : ℤ, (err x D j-err X D J)*(3^a*2^D/2^i)=(z:ℝ) := by
  have f := times q s t
  by_cases b : i≤j ∧ i≤J
  · obtain ⟨m,M⟩ := scaleUp (D:=D) b.1 p
    obtain ⟨n,N⟩ := scaleUp (D:=D) b.2 r
    refine ⟨(m:ℤ)-n-((x/2^i:ℕ):ℤ)*3^a+((X/2^i:ℕ):ℤ)*3^a,?_⟩
    have w : (x:ℝ)+2^i*(↑(X/2^i:ℕ):ℝ)=(X:ℝ)+2^i*(↑(x/2^i:ℕ):ℝ) := by
      exact_mod_cast (show x+2^i*(X/2^i)=X+2^i*(x/2^i) by
        have := Nat.mod_add_div x (2^i)
        have := Nat.mod_add_div X (2^i)
        omega)
    generalize x/2^i=P, X/2^i=Q at w ⊢
    push_cast
    rw [← M,← N]
    field_simp
    linear_combination -w
  have l : j=J := by omega
  subst J
  exact ⟨0,by rw [preErr D q (by omega : j ≤ i)];simp⟩

theorem localExact {D x X j k J K i L : ℕ} (s : First D x j) (t : First D (x+1) k)
    (u : First D X J) (v : First D (X+1) K)
    (q : x%2^i=X%2^i) (b : max j k ≤ i+L) (c : max J K ≤ i+L)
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
  have f : (x+1)%2^i=(X+1)%2^i := Nat.ModEq.add_right 1 q
  obtain ⟨m,M⟩ := diff (a:=a) f t v (by unfold a;omega) (by unfold a;omega)
  obtain ⟨n,N⟩ := diff (a:=a) q s u (by unfold a;omega) (by unfold a;omega)
  have E : (skew x D j k-skew X D J K)*R=(m:ℝ)-n := by
    rw [← M,← N];unfold skew R;ring
  have h : |(m:ℝ)-n|<1 := by
    rw [← E,abs_mul,abs_of_pos p]
    exact (mul_lt_mul_of_pos_right e p).trans_le
      (by rw [one_div,inv_mul_le_iff₀ (by positivity),mul_one];exact z)
  have y : |m-n|<1 := by exact_mod_cast h
  rw [abs_lt] at y
  have eq : m=n := by omega
  rw [eq,sub_self] at E
  exact sub_eq_zero.mp ((mul_eq_zero.mp E).resolve_right p.ne')


theorem lastBits {D x X j k J K i L : ℕ} (s : First D x j) (t : First D (x+1) k)
    (u : First D X J) (v : First D (X+1) K)
    (q : x%2^i=X%2^i) (l : min j k ≤ i) (b : max j k ≤ i+L) (c : max J K ≤ i+L)
    (e : |skew x D j k-skew X D J K|<1/2^L) :
    x%2^max j k=X%2^max j k :=
  (IslandPortSpread.nest s t l q.symm ⟨J,K,u,v,localExact s t u v q b c e⟩).symm
#print axioms lastBits
end
end IslandPortLocal
