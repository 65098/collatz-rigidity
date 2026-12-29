import TreeSidon

/-! Replace the clock cutoff in the multiplicative Sidon criterion by
a common bound on the height of the odd unit ancestors. -/
namespace TreeSidonHeight
open Q1Retention RecordEncode
variable {x y d X r h : ℕ}

def source (y d X x : ℕ) : Prop :=
  x%2=1 ∧ x%3≠0 ∧ x≤X ∧ ∃ r≤d, S^[r] x=y

theorem height (l : 4*(3:ℝ)^(2*d)*(3/2:ℝ)^d < y)
    (o : x%2=1) (a : x≤X) (s : r≤d) (e : S^[r] x=y) :
    (2:ℝ)^(word x r).sum*y ≤ 2*3^d*X := by
  obtain ⟨b,q,u⟩ := TreeSidon.affine o r
  rw [e] at q
  have g : (2:ℝ)^(word x r).sum*y = 3^r*x+b := by exact_mod_cast q
  have f : 2*((3/2:ℝ)^r-1) ≤ y := by
    have w := pow_le_pow_right₀ (show (1:ℝ)≤3/2 by norm_num) s
    have v := one_le_pow₀ (show (1:ℝ)≤3 by norm_num) (n:=2*d)
    linarith only [l,w,show (0:ℝ)≤(3/2)^d by positivity,
      mul_le_mul_of_nonneg_right v (show (0:ℝ)≤(3/2)^d by positivity)]
  have k : (3:ℝ)^r*x ≤ 3^d*X := mul_le_mul
    (pow_le_pow_right₀ (by norm_num) s) (Nat.cast_le.mpr a) (by positivity) (by positivity)
  linarith only [g,u,k,mul_le_mul_of_nonneg_left f (show (0:ℝ)≤2^(word x r).sum by positivity)]

theorem clock (l : 4*(3:ℝ)^(2*d)*(3/2:ℝ)^d < y)
    (m : 2*(3:ℝ)^d*X*((3/2:ℝ)^d)^2 < (y:ℝ)^2)
    (o : x%2=1) (a : x≤X) (s : r≤d) (e : S^[r] x=y) :
    (2:ℝ)^(word x r).sum*((3/2:ℝ)^d)^2 < y := by
  have p : (0:ℝ)<y := lt_trans (by positivity) l
  apply lt_of_mul_lt_mul_right _ p.le
  rw [mul_right_comm,←sq (y:ℝ)]
  exact (mul_le_mul_of_nonneg_right (height l o a s e) (sq_nonneg _)).trans_lt m

theorem bound (l : 4*(3:ℝ)^(2*d)*(3/2:ℝ)^d < y)
    (m : 2*(3:ℝ)^d*X*((3/2:ℝ)^d)^2 < (y:ℝ)^2) :
    TreeSidon.Sidon (source y d X) := by
  rintro a b c f ⟨oa,ua,xa,i,si,ei⟩ ⟨ob,ub,xb,j,sj,ej⟩
    ⟨oc,uc,xc,k,sk,ek⟩ ⟨of',uf,xf,n,sn,en⟩
  let P := fun h : ℕ => (2:ℝ)^h*((3/2:ℝ)^d)^2 < y
  have join {r t} (p : P r) (q : P t) : P (max r t) := by
    rcases le_total r t with w|w
    · rwa [max_eq_right w]
    rwa [max_eq_left w]
  have z := join (join (clock l m oa xa si ei) (clock l m ob xb sj ej))
    (join (clock l m oc xc sk ek) (clock l m of' xf sn en))
  exact TreeSidon.actual l z
    ⟨oa,ua,i,si,by omega,ei⟩ ⟨ob,ub,j,sj,by omega,ej⟩
    ⟨oc,uc,k,sk,by omega,ek⟩ ⟨of',uf,n,sn,by omega,en⟩

#print axioms height
#print axioms clock
#print axioms bound
end TreeSidonHeight
