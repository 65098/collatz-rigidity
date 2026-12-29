import PaperTernaryGap

/-! Multiplicative Sidon property for odd unit ancestors of a common target.
Depth witnesses need not agree. A positive minimum depth improves the second
size condition by another power of two. -/
namespace PaperTernary
open TreeSidon TreeSidonHeight RecordEncode Q1Retention
variable {x y X b d h r : ℕ}

theorem offsets {t₁ t₂ t₃ t₄ : ℝ} {e₁ e₂ e₃ e₄ r₁ r₂ r₃ r₄ : ℕ}
    (l : 4*(3:ℝ)^(2*d)*(3/2:ℝ)^d < y)
    (a₁ : 0≤t₁ ∧ t₁≤(3/2:ℝ)^r₁) (a₂ : 0≤t₂ ∧ t₂≤(3/2:ℝ)^r₂)
    (a₃ : 0≤t₃ ∧ t₃≤(3/2:ℝ)^r₃) (a₄ : 0≤t₄ ∧ t₄≤(3/2:ℝ)^r₄)
    (l₁ : r₁≤d) (l₂ : r₂≤d) (l₃ : r₃≤d) (l₄ : r₄≤d)
    (eq : ((2:ℝ)^e₁/3^r₁*(y-t₁))*((2:ℝ)^e₂/3^r₂*(y-t₂)) =
      ((2:ℝ)^e₃/3^r₃*(y-t₃))*((2:ℝ)^e₄/3^r₄*(y-t₄))) :
    (y-t₁)*(y-t₂)=(y-t₃)*(y-t₄) ∧ r₁+r₂=r₃+r₄ ∧ e₁+e₂=e₃+e₄ := by
  have p : 0<(3/2:ℝ)^d := by positivity
  have bd {t : ℝ} {r : ℕ} (a : 0≤t ∧ t≤(3/2:ℝ)^r) (s : r≤d) :
      0≤t ∧ t≤(3/2:ℝ)^d := ⟨a.1,a.2.trans (pow_le_pow_right₀ (by norm_num) s)⟩
  have q := TreeSidonGap.equal p l (bd a₁ l₁) (bd a₂ l₂) (bd a₃ l₃)
    (bd a₄ l₄) l₁ l₂ l₃ l₄ eq
  have w := one_le_pow₀ (by norm_num : (1:ℝ)≤3) (n:=2*d)
  have g : (3/2:ℝ)^d < y := by linarith only [l,p,mul_le_mul_of_nonneg_right w p.le]
  have pos := mul_pos (sub_pos.mpr ((bd a₁ l₁).2.trans_lt g))
    (sub_pos.mpr ((bd a₂ l₂).2.trans_lt g))
  rw [mul_mul_mul_comm,mul_mul_mul_comm ((2:ℝ)^e₃/3^r₃),←q] at eq
  have k := mul_right_cancel₀ pos.ne' eq
  have u : (3:ℝ)^(r₁+r₂)*2^(e₃+e₄) = 3^(r₃+r₄)*2^(e₁+e₂) := by
    simp only [pow_add]
    field_simp at k
    linarith only [k]
  exact ⟨q,(align u).1,(align u).2.symm⟩

def branch (y b d h x : ℕ) : Prop :=
  x%2=1 ∧ x%3≠0 ∧ ∃ r, b≤r ∧ r≤d ∧ (word x r).sum ≤ h ∧ S^[r] x=y

theorem represent (a : branch y b d h x) :
    x%2=1 ∧ x%3≠0 ∧ ∃ r, b≤r ∧ r≤d ∧ ∃ e≤h, ∃ t : ℝ,
      (0≤t ∧ t≤(3/2:ℝ)^r) ∧ (x:ℝ) = 2^e/3^r*((y:ℝ)-t) := by
  obtain ⟨o,u,r,v,w,g,z⟩ := a
  obtain ⟨k,i,j⟩ := affine o r
  rw [z] at i
  let E := (word x r).sum
  refine ⟨o,u,r,v,w,E,g,k/(2:ℝ)^E,⟨by positivity,?_⟩,?_⟩
  · rw [div_le_iff₀ (by positivity),mul_comm]
    exact j.trans (mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) (by positivity))
  have h₁ : (2:ℝ)^E*y = (3:ℝ)^r*x+k := by exact_mod_cast i
  field_simp
  linarith only [h₁]

theorem clockBound
    (l : 4*(3:ℝ)^(2*d)*(3/2:ℝ)^d < y)
    (m : (2:ℝ)^h*(3/2)^d < 2^b*y) : Sidon (branch y b d h) := by
  intro x₁ x₂ x₃ x₄ a₁ a₂ a₃ a₄ e
  obtain ⟨o₁,u₁,r₁,b₁,l₁,e₁,h₁,t₁,g₁,v₁⟩ := represent a₁
  obtain ⟨o₂,u₂,r₂,b₂,l₂,e₂,h₂,t₂,g₂,v₂⟩ := represent a₂
  obtain ⟨o₃,u₃,r₃,b₃,l₃,e₃,h₃,t₃,g₃,v₃⟩ := represent a₃
  obtain ⟨o₄,u₄,r₄,b₄,l₄,e₄,h₄,t₄,g₄,v₄⟩ := represent a₄
  have f : (x₁:ℝ)*x₂=(x₃:ℝ)*x₄ := by exact_mod_cast e
  rw [v₁,v₂,v₃,v₄] at f
  obtain ⟨q,j,_⟩ := offsets l g₁ g₂ g₃ g₄ l₁ l₂ l₃ l₄ f
  let r := min (min r₁ r₂) (min r₃ r₄)
  have c {i k : ℕ} {s t : ℝ} (a : 0≤s ∧ s≤(3/2:ℝ)^i)
      (z : 0≤t ∧ t≤(3/2:ℝ)^k) (w : i+k≤d+r) :
      0≤s*t ∧ s*t≤(3/2:ℝ)^(d+r) := by
    refine ⟨mul_nonneg a.1 z.1, (mul_le_mul a.2 z.2 z.1 (by positivity)).trans ?_⟩
    rw [←pow_add]
    exact pow_le_pow_right₀ (by norm_num) w
  have s₁ : r₁+r₂ ≤ d+r := by unfold r; omega
  have s₂ : r₃+r₄ ≤ d+r := by omega
  rcases pair (mesh h₁ (show r≤r₁ by unfold r; omega) v₁)
    (mesh h₂ (by unfold r; omega) v₂) (mesh h₃ (by unfold r; omega) v₃)
    (mesh h₄ (by unfold r; omega) v₄) (c g₃ g₄ s₂) (c g₁ g₂ s₁)
    m (by unfold r; omega) q with ⟨a,z⟩|⟨a,z⟩
  · exact Or.inl ⟨recover o₁ u₁ o₃ u₃ v₁ v₃ a,recover o₂ u₂ o₄ u₄ v₂ v₄ z⟩
  exact Or.inr ⟨recover o₁ u₁ o₄ u₄ v₁ v₄ a,recover o₂ u₂ o₃ u₃ v₂ v₃ z⟩

def band (y b d X x : ℕ) : Prop :=
  x%2=1 ∧ x%3≠0 ∧ x≤X ∧ ∃ r, b≤r ∧ r≤d ∧ S^[r] x=y

theorem clock (l : 4*(3:ℝ)^(2*d)*(3/2:ℝ)^d < y)
    (m : 2*(3:ℝ)^d*X*(3/2:ℝ)^d < 2^b*(y:ℝ)^2)
    (o : x%2=1) (a : x≤X) (s : r≤d) (e : S^[r] x=y) :
    (2:ℝ)^(word x r).sum*(3/2:ℝ)^d < 2^b*y := by
  have p : (0:ℝ)<y := lt_trans (by positivity) l
  apply lt_of_mul_lt_mul_right _ p.le
  rw [mul_right_comm,mul_assoc ((2:ℝ)^b),←sq (y:ℝ)]
  exact (mul_le_mul_of_nonneg_right (height l o a s e) (by positivity)).trans_lt m

theorem bandBound (l : 4*(3:ℝ)^(2*d)*(3/2:ℝ)^d < y)
    (m : 2*(3:ℝ)^d*X*(3/2:ℝ)^d < 2^b*(y:ℝ)^2) :
    TreeSidon.Sidon (band y b d X) := by
  rintro a b' c f ⟨oa,ua,xa,i,bi,si,ei⟩ ⟨ob,ub,xb,j,bj,sj,ej⟩
    ⟨oc,uc,xc,k,bk,sk,ek⟩ ⟨of',uf,xf,n,bn,sn,en⟩
  let P := fun h : ℕ => (2:ℝ)^h*(3/2:ℝ)^d < 2^b*y
  have join {r t} (p : P r) (q : P t) : P (max r t) := by
    rcases le_total r t with w|w
    · rwa [max_eq_right w]
    rwa [max_eq_left w]
  have z := join (join (clock l m oa xa si ei) (clock l m ob xb sj ej))
    (join (clock l m oc xc sk ek) (clock l m of' xf sn en))
  exact clockBound l z
    ⟨oa,ua,i,bi,si,by omega,ei⟩ ⟨ob,ub,j,bj,sj,by omega,ej⟩
    ⟨oc,uc,k,bk,sk,by omega,ek⟩ ⟨of',uf,n,bn,sn,by omega,en⟩


/-- Mixed-depth version, including depth zero and repeated factors. -/
theorem bound (l : 4*(3:ℝ)^(2*d)*(3/2:ℝ)^d < y)
    (m : 2*(3:ℝ)^d*X*(3/2:ℝ)^d < (y:ℝ)^2) :
    Sidon (source y d X) := by
  have v : source y d X = band y 0 d X := by
    funext x
    simp [source,band]
  rw [v]
  apply bandBound l
  simpa using m

#print axioms offsets
#print axioms bandBound
#print axioms bound
#print axioms clockBound
end PaperTernary
