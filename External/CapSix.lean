import RecordTree

/-! Two unit parents among the first six exponents of every odd 3-adic unit. -/
namespace CapSix
open Q1Retention

def root (y e : ℕ) := (2^e*y-1)/3

def valid (y e : ℕ) :=
  1 ≤ e ∧ e ≤ 6 ∧ 0 < root y e ∧ root y e % 2 = 1 ∧ ¬ 3 ∣ root y e ∧
    S (root y e) = y ∧ 2^e*y = 3*root y e+1 ∧ root y e ≤ 64*y/3

theorem residue {y : ℕ} (u : ¬ 3 ∣ y) :
    ∃ e f : ℕ, 1 ≤ e ∧ e < f ∧ f ≤ 6 ∧
      (2^e*y%9=4 ∨ 2^e*y%9=7) ∧ (2^f*y%9=4 ∨ 2^f*y%9=7) := by
  have r : y%9=1 ∨ y%9=2 ∨ y%9=4 ∨ y%9=5 ∨ y%9=7 ∨ y%9=8 := by omega
  rcases r with h|h|h|h|h|h
  · exact ⟨2,4,by norm_num [Nat.mul_mod _ y 9,h]⟩
  · exact ⟨1,3,by norm_num [Nat.mul_mod _ y 9,h]⟩
  · exact ⟨2,6,by norm_num [Nat.mul_mod _ y 9,h]⟩
  · exact ⟨3,5,by norm_num [Nat.mul_mod _ y 9,h]⟩
  · exact ⟨4,6,by norm_num [Nat.mul_mod _ y 9,h]⟩
  · exact ⟨1,5,by norm_num [Nat.mul_mod _ y 9,h]⟩

theorem certify {y e : ℕ} (o : y%2=1) (a : 1 ≤ e) (b : e ≤ 6)
    (r : 2^e*y%9=4 ∨ 2^e*y%9=7) : valid y e := by
  cases e with
  | zero => omega
  | succ j =>
    obtain ⟨odd,back,eq⟩ := RecordTree.parent (j:=j) o (by omega)
    change root y (j+1) % 2 = 1 at odd
    change 2^(j+1)*y = 3*root y (j+1)+1 at eq
    have w : 2^(j+1)*y ≤ 64*y := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) b)
    exact ⟨a,b,by omega,odd,by omega,back,eq,by omega⟩

theorem two {y : ℕ} (o : y%2=1) (u : ¬ 3 ∣ y) :
    ∃ e f : ℕ, e < f ∧ valid y e ∧ valid y f ∧ root y e < root y f := by
  obtain ⟨e,f,a,b,c,d,g⟩ := residue u
  have p := certify o a (by omega) d
  have q := certify o (by omega) c g
  have lt := Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right (by decide : 1<2) b)
    (by omega : 0<y)
  rw [p.2.2.2.2.2.2.1,q.2.2.2.2.2.2.1] at lt
  exact ⟨e,f,b,p,q,by omega⟩

theorem avoid {y : ℕ} (o : y%2=1) (u : ¬ 3 ∣ y) (x : ℕ) :
    ∃ e : ℕ, valid y e ∧ root y e ≠ x := by
  obtain ⟨e,f,_,p,q,r⟩ := two o u
  by_cases a : root y e = x
  · exact ⟨f,q,by omega⟩
  exact ⟨e,p,a⟩

theorem side {y : ℕ} (o : y%2=1) (u : ¬ 3 ∣ y) (x : ℕ) :
    ∃ z : ℕ, z ≠ x ∧ 0 < z ∧ z%2=1 ∧ ¬ 3 ∣ z ∧ S z=y ∧ z ≤ 64*y/3 := by
  obtain ⟨e,⟨_,_,p,a,b,c,_,d⟩,h⟩ := avoid o u x
  exact ⟨root y e,h,p,a,b,c,d⟩

#print axioms two
#print axioms avoid
#print axioms side
end CapSix
