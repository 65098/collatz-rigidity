import TreeSidonOffset
import TreeSidonGap
import RecordEncode

namespace TreeSidon
open RecordEncode Q1Retention
variable {x y d h r : ℕ}

theorem affine (o : x%2=1) (r : ℕ) :
    ∃ b : ℕ, 2^(word x r).sum * S^[r] x = 3^r*x+b ∧
      (b:ℝ) ≤ (2:ℝ)^(word x r).sum * ((3/2:ℝ)^r-1) := by
  induction r with
  | zero => exact ⟨0,by simp [word]⟩
  | succ r ih =>
    obtain ⟨b,p,q⟩ := ih
    obtain ⟨l,e⟩ := digit_spec (PeriodSpine.oddIter (by omega) o r)
    refine ⟨3*b+2^(word x r).sum,?_,?_⟩
    · rw [word,List.sum_cons,pow_add,mul_comm (2^digit _),mul_assoc,
        Function.iterate_succ_apply',e,pow_succ']
      linear_combination 3 * p
    rw [word,List.sum_cons,pow_add,pow_succ']
    push_cast
    have u : (2:ℝ) ≤ 2^digit (S^[r] x) := by
      simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) l
    have v : 0 ≤ 3/2*(3/2:ℝ)^r-1 := by
      rw [←pow_succ']
      exact sub_nonneg.mpr (one_le_pow₀ (by norm_num))
    apply le_trans _ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right u (by positivity : 0 ≤ (2:ℝ)^(word x r).sum)) v)
    linarith only [q]

def Rep (y d h x : ℕ) : Prop :=
  x%2=1 ∧ x%3≠0 ∧ ∃ r ≤ d, ∃ e ≤ h, ∃ t : ℝ,
    TreeSidonOffset.Grid h ((3/2:ℝ)^d) t ∧ (x:ℝ) = 2^e/3^r*((y:ℝ)-t)

def Ancestor (y d h x : ℕ) : Prop :=
  x%2=1 ∧ x%3≠0 ∧ ∃ r ≤ d, (word x r).sum ≤ h ∧ S^[r] x = y

def Sidon (P : ℕ → Prop) : Prop :=
  ∀ {x₁ x₂ x₃ x₄ : ℕ}, P x₁ → P x₂ → P x₃ → P x₄ → x₁*x₂=x₃*x₄ →
    (x₁=x₃ ∧ x₂=x₄) ∨ (x₁=x₄ ∧ x₂=x₃)

theorem rep (a : Ancestor y d h x) : Rep y d h x := by
  obtain ⟨o,u,r,l,v,rfl⟩ := a
  obtain ⟨b,p,q⟩ := affine o r
  let e := (word x r).sum
  change e ≤ h at v
  refine ⟨o,u,r,l,e,v,b/(2:ℝ)^e,⟨by positivity,?_,?_⟩,?_⟩
  · rw [div_le_iff₀ (by positivity),mul_comm]
    apply q.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (sub_le_self _ zero_le_one).trans (pow_le_pow_right₀ (by norm_num) l)
  · refine ⟨2^(h-e)*b,?_⟩
    push_cast
    rw [←mul_div_assoc,div_eq_iff (by positivity),mul_right_comm,←pow_add,
      Nat.sub_add_cancel v]
  have f : (2:ℝ)^e*S^[r] x = (3:ℝ)^r*x+b := by exact_mod_cast p
  field_simp
  linarith only [f]

theorem recover {x z e f r s : ℕ} {A B : ℝ}
    (o : x%2=1) (u : x%3≠0) (p : z%2=1) (v : z%3≠0)
    (a : (x:ℝ) = 2^e/3^r*(y-A)) (b : (z:ℝ) = 2^f/3^s*(y-B)) (t : A=B) :
    x=z := by
  apply TreeSidonOffset.unique (r:=r) (r':=s) (e:=e) (e':=f) o u p v
  rw [a,b,t]
  field_simp

theorem represented
    (l : 4*(3:ℝ)^(2*d)*(3/2:ℝ)^d < y)
    (m : (2:ℝ)^h*((3/2:ℝ)^d)^2 < y) : Sidon (Rep y d h) := by
  intro x₁ x₂ x₃ x₄ a₁ a₂ a₃ a₄ e
  obtain ⟨o₁,u₁,r₁,l₁,e₁,_,t₁,g₁,v₁⟩ := a₁
  obtain ⟨o₂,u₂,r₂,l₂,e₂,_,t₂,g₂,v₂⟩ := a₂
  obtain ⟨o₃,u₃,r₃,l₃,e₃,_,t₃,g₃,v₃⟩ := a₃
  obtain ⟨o₄,u₄,r₄,l₄,e₄,_,t₄,g₄,v₄⟩ := a₄
  have p : 0 < (3/2:ℝ)^d := by positivity
  have f : (x₁:ℝ)*x₂=(x₃:ℝ)*x₄ := by exact_mod_cast e
  rw [v₁,v₂,v₃,v₄] at f
  have q := TreeSidonGap.equal p l ⟨g₁.1,g₁.2.1⟩ ⟨g₂.1,g₂.2.1⟩
    ⟨g₃.1,g₃.2.1⟩ ⟨g₄.1,g₄.2.1⟩ l₁ l₂ l₃ l₄ f
  rcases TreeSidonOffset.pair p m g₁ g₂ g₃ g₄ q with ⟨a,b⟩|⟨a,b⟩
  · exact Or.inl ⟨recover o₁ u₁ o₃ u₃ v₁ v₃ a,recover o₂ u₂ o₄ u₄ v₂ v₄ b⟩
  exact Or.inr ⟨recover o₁ u₁ o₄ u₄ v₁ v₄ a,recover o₂ u₂ o₃ u₃ v₂ v₃ b⟩

theorem actual
    (l : 4*(3:ℝ)^(2*d)*(3/2:ℝ)^d < y)
    (m : (2:ℝ)^h*((3/2:ℝ)^d)^2 < y) : Sidon (Ancestor y d h) :=
  fun a b c f => represented l m (rep a) (rep b) (rep c) (rep f)

#print axioms affine
#print axioms rep
#print axioms represented
#print axioms actual
end TreeSidon
