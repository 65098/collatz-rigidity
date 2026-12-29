import TreeSidonHeight

/-! A common target and both height inequalities do not suffice if odd
ancestors divisible by three are admitted. The obstruction persists along
an unbounded progression of targets. -/
namespace PaperNonunit
open TreeSidon TreeSidonHeight Q1Retention

def unrestricted (y d X x : ℕ) := x%2=1 ∧ x≤X ∧ ∃ r≤d, S^[r] x=y

def target (n : ℕ) := 54*n+47
def left (n : ℕ) := 64*n+55
def right (n : ℕ) := 16777216*n+14602391
def cap (n : ℕ) := 3*right n

theorem step {x y j : ℕ} (o : x%2=1) (p : y%2=1)
    (e : 3*x+1=2^(j+1)*y) : S x=y := by
  have t (k : ℕ) : oddPart (2^k*y)=y := by
    induction k with
    | zero => simpa using od y p
    | succ k ih => rw [pow_succ',mul_assoc,ev,ih]
  rw [S,CrossScale.T,if_neg (by omega),e,pow_succ',mul_assoc,Nat.mul_div_cancel_left _ (by decide)]
  exact t j

theorem parity {a c : ℕ} (n : ℕ) (p : a%2=0) (q : c%2=1) :
    (a*n+c)%2=1 := by
  rw [Nat.add_mod,Nat.mul_mod,p,q]
  simp

theorem affineStep {a b c d j : ℕ} (n : ℕ)
  (h : a%2=0 ∧ b%2=1 ∧ c%2=0 ∧ d%2=1 ∧ 3*a=2^(j+1)*c ∧ 3*b+1=2^(j+1)*d) :
  S (a*n+b) = c*n+d := by
  apply step (j:=j) (parity n h.1 h.2.1) (parity n h.2.2.1 h.2.2.2.1)
  rw [Nat.mul_add, ← Nat.mul_assoc, h.2.2.2.2.1, Nat.add_assoc, h.2.2.2.2.2, Nat.mul_assoc, ← Nat.mul_add]

theorem seq {x b c d e : ℕ} (h : S x=b) (g : S b=c) (i : S c=d)
    (j : S (3*x) = e) (k : S e=d) : S^[3] x=d ∧ S^[2] (3*x)=d := 
  ⟨((congrArg (fun x => S (S x)) h).trans (congrArg S g)).trans i,(congrArg S j).trans k⟩

theorem first (n : ℕ) : S^[3] (left n) = target n ∧ S^[2] (3*left n) = target n := by
  unfold target left
  apply seq (b:=96*n+83) (c:=144*n+125) (e:=36*n+31)
  · exact affineStep (j:=0) n (by decide)
  · exact affineStep (j:=0) n (by decide)
  · exact affineStep (j:=2) n (by decide)
  · rw [Nat.mul_add, ← Nat.mul_assoc]
    exact affineStep (j:=3) n (by decide)
  · exact affineStep (j:=0) n (by decide)

theorem second (n : ℕ) : S^[3] (right n) = target n ∧ S^[2] (3*right n) = target n := by
  unfold target right
  apply seq (b:=25165824*n+21903587) (c:=37748736*n+32855381) (e:=9437184*n+8213845)
  · exact affineStep (j:=0) n (by decide)
  · exact affineStep (j:=0) n (by decide)
  · exact affineStep (j:=20) n (by decide)
  · rw [Nat.mul_add, ← Nat.mul_assoc]
    exact affineStep (j:=3) n (by decide)
  · exact affineStep (j:=18) n (by decide)

theorem failure (n : ℕ) : ¬ Sidon (unrestricted (target n) 3 (cap n)) := by
  have cmp : left n < right n := by unfold left right; omega
  have p : 0 < left n := by unfold left; omega
  have a : unrestricted (target n) 3 (cap n) (left n) :=
    ⟨by unfold left;apply parity <;> decide,by unfold cap;omega,3,le_rfl,(first n).1⟩
  have b : unrestricted (target n) 3 (cap n) (3*right n) :=
    ⟨by unfold right;rw [Nat.mul_mod, parity n (by decide) (by decide)],le_rfl,2,by decide,(second n).2⟩
  have c : unrestricted (target n) 3 (cap n) (right n) :=
    ⟨by unfold right;apply parity <;> decide,by unfold cap;omega,3,le_rfl,(second n).1⟩
  have d : unrestricted (target n) 3 (cap n) (3*left n) :=
    ⟨by unfold left;rw [Nat.mul_mod, parity n (by decide) (by decide)],by unfold cap;omega,2,by decide,(first n).2⟩
  intro s
  rcases s a b c d (by ring) with h|h <;> omega

theorem counterexample (n : ℕ) (l : 10000000 ≤ n) :
    (target n)%2=1 ∧ (target n)%3≠0 ∧
    8*(3:ℝ)^(2*3)*(3/2:ℝ)^3 < target n ∧
    2*(3:ℝ)^3*cap n*(3/2:ℝ)^3 < (target n:ℝ)^2 ∧
    ¬ Sidon (unrestricted (target n) 3 (cap n)) := by
  refine ⟨by unfold target;omega,by unfold target;omega,?_,?_,failure n⟩
  all_goals
    have p : (10000000:ℝ) ≤ n := by exact_mod_cast l
    unfold target
    norm_num [cap, right]
    nlinarith only [p,mul_le_mul_of_nonneg_right p (Nat.cast_nonneg n)]

#print axioms failure
#print axioms counterexample
end PaperNonunit
