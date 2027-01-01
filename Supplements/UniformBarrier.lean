import Mathlib.Analysis.PSeries
import ActiveSurvival
import Mathlib.Tactic
namespace UniformBarrier
open ActiveWalk Filter Finset
noncomputable section

def loss (R : ℝ) (s : S) : ℝ := 2*R*s.1-(s.1:ℝ)^2

theorem one (R : ℝ) (p : 1≤R) (s : S) :
    loss R s ≤ mean (loss R) s + live s := by
  rcases s with ⟨k,b⟩
  by_cases e : (k,b) = dead
  · rw [e,mean,show L dead=dead by decide,show ActiveWalk.R dead=dead by decide]
    simp [dead,loss,live]
  rw [mean,live,if_neg e]
  by_cases w : b%2=0
  · simp [L,ActiveWalk.R,w,loss]
  by_cases v : k=0
  · subst k
    simp [L,ActiveWalk.R,w,loss]
    linarith
  simp [L,ActiveWalk.R,w,v,loss,Nat.cast_sub (by omega : 1≤k)]
  linarith

theorem lowerTree (R : ℝ) (p : 1≤R) (n : ℕ) (s : S) :
    loss R s ≤ R^2 * tree live n s + ∑ i ∈ range n, tree live i s := by
  induction n generalizing s with
  | zero =>
    rw [tree,sum_range_zero,add_zero]
    unfold live
    split
    · subst s; simp [loss,dead]
    · unfold loss; nlinarith [sq_nonneg (R-s.1)]
  | succ n ih =>
    rw [tree,mean,sum_range_succ']
    simp only [tree,mean,add_div,sum_add_distrib,← sum_div]
    have z := one R p s
    unfold mean at z
    nlinarith [ih (L s),ih (ActiveWalk.R s)]

theorem flags (n K : ℕ) (s : S) (p : s.1+n≤K) : tree (flag K) n s=tree live n s := by
  induction n generalizing s with
  | zero =>
    have l : s.1≤K := by omega
    by_cases e : s=dead <;> simp [tree,flag,live,e,l]
  | succ n ih =>
    rw [tree,tree,mean,mean,ih (L s),ih (ActiveWalk.R s)]
    · unfold ActiveWalk.R; split_ifs <;> simp only <;> omega
    · unfold L; split <;> simp only <;> omega

def frac (n : ℕ) := (PrimitiveRoots.tally (SummitResidue.Bad n) (2^n):ℝ)/2^n

theorem identify (n : ℕ) : frac n = tree live n peak := by
  have u (x k : ℕ) : Clock24.odds x k≤k := by
    induction k with
    | zero => exact le_rfl
    | succ k ih => rw [Clock24.odds];omega
  have y : SummitResidue.Bad n=AdjacentSmall.active n n := by
    funext x;apply propext
    simp only [AdjacentSmall.active,AdjacentSmall.gap]
    exact ⟨fun e => ⟨e,by have := u x n;have := u (x+1) n;omega⟩,And.left⟩
  unfold frac
  rw [y]
  change ActiveWalk.rate n n = _
  rw [event]
  exact flags n n peak (by simp [peak])

def acc (n : ℕ) := ∑ i ∈ range n, frac i

theorem start : frac 0 = 1 := by
  rw [identify,tree,live,if_neg (by decide : peak ≠ dead)]

theorem positive (n : ℕ) : 0 ≤ frac n := by unfold frac; positivity

theorem inc (n : ℕ) : acc (n+1) = acc n + frac n := sum_range_succ _ _

theorem mono : Monotone acc := monotone_nat_of_le_succ (fun n => by
  rw [inc];exact le_add_of_nonneg_right (positive n))

theorem tailBound (n : ℕ) (R : ℝ) (p : 1≤R) :
    2*R ≤ R^2*frac (n+1) + acc (n+1) := by
  rw [identify,tree,mean]
  unfold acc
  rw [sum_range_succ',start]
  simp only [identify,tree,mean,add_div,sum_add_distrib,← sum_div]
  have a := lowerTree R p n (L peak)
  have b := lowerTree R p n (ActiveWalk.R peak)
  have e : loss R (L peak) = 2*R-1 := by simp [loss,L,peak]
  have f : loss R (ActiveWalk.R peak) = 2*R-1 := by simp [loss,ActiveWalk.R,peak]
  rw [e] at a
  rw [f] at b
  linarith

theorem product (n : ℕ) : 1 ≤ acc (n+1) * frac (n+1) := by
  have h : 1≤acc (n+1) := by
    have e := mono (show 1≤n+1 by omega)
    simpa [acc,start] using e
  have g := tailBound n _ h
  apply le_of_mul_le_mul_left _ (show 0<acc (n+1) by linarith)
  nlinarith

theorem growth (n : ℕ) : 1+2*(n:ℝ) ≤ acc (n+1)^2 := by
  induction n with
  | zero => simp [acc,start]
  | succ n ih =>
    rw [inc (n+1),Nat.cast_succ]
    nlinarith [product n,sq_nonneg (frac (n+1))]

theorem decreasing : Antitone frac := by
  have step (n : ℕ) (s : S) : tree live (n+1) s ≤ tree live n s := by
    induction n generalizing s with
    | zero => exact liveFalls s
    | succ n ih =>
      change mean (tree live (n+1)) s ≤ mean (tree live n) s
      unfold mean
      linarith [ih (L s),ih (ActiveWalk.R s)]
  apply antitone_nat_of_succ_le
  intro n
  rw [identify,identify]
  exact step _ _

theorem partialUpper {C : ℝ} (p : 0≤C) (w : ∀ k : ℕ, 1≤k → k*frac (k^2)≤C)
    (k : ℕ) : acc ((k+1)^2) ≤ 1+3*C*k := by
  induction k with
  | zero => simp [acc,start]
  | succ k ih =>
    let j := k+1
    have q : acc ((j+1)^2) ≤ acc (j^2) + 3*C := by
      rw [show (j+1)^2=j^2+(2*j+1) by ring,acc,sum_range_add]
      apply add_le_add_right
      have a : (∑ i ∈ range (2*j+1), frac (j^2+i)) ≤
          ∑ _i ∈ range (2*j+1), frac (j^2) :=
        sum_le_sum (fun i _ => decreasing (by omega))
      refine a.trans ?_
      rw [sum_const,card_range,nsmul_eq_mul]
      push_cast
      have b : (1:ℝ)≤j := by exact_mod_cast Nat.succ_pos k
      nlinarith [w j (Nat.succ_pos k),positive (j^2)]
    unfold j at q
    rw [Nat.cast_succ]
    linarith

theorem envelope :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ k n : ℕ, n ≤ (k+1)^2 →
       1 ≤ (D*(k+1:ℝ))*frac n := by
  obtain ⟨C,p,w⟩ := allBad
  refine ⟨1+3*C,by linarith,?_⟩
  intro k n b
  have h := partialUpper p w k
  have l : 1+3*C*k ≤ (1+3*C)*(k+1:ℝ) := by linarith [(Nat.cast_nonneg (α:=ℝ) k)]
  obtain ⟨j,e⟩ := Nat.exists_eq_succ_of_ne_zero (by positivity : (k+1)^2≠0)
  have g := product j
  rw [Nat.succ_eq_add_one] at e
  rw [←e] at g
  exact g.trans (mul_le_mul (h.trans l) (decreasing b) (positive _) (by positivity))

theorem quadraticImpossible (K : ℕ) (d : ℕ → ℕ)
    (u : ∀ᶠ h in atTop, d h ≤ ((K+1)*(h+1))^2) :
    ¬Summable (fun h => frac (d h)) := by
  obtain ⟨D,p,e⟩ := envelope
  intro s
  have v := s.mul_left (D*(K+1:ℝ))
  have m : Summable (fun h : ℕ => 1/((h:ℝ)+1)) := by
    apply Summable.of_norm_bounded_eventually v
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [u] with h b
    have l := e (K*h+K+h) (d h) (by rw [show K*h+K+h+1=(K+1)*(h+1) by ring];exact b)
    rw [Real.norm_of_nonneg (by positivity),div_le_iff₀ (by positivity)]
    push_cast at l
    linarith
  apply Real.not_summable_one_div_natCast
  rw [← summable_nat_add_iff 1]
  simpa using m
#print axioms one
#print axioms lowerTree
#print axioms flags
#print axioms identify
#print axioms start
#print axioms positive
#print axioms inc
#print axioms mono
#print axioms tailBound
#print axioms product
#print axioms growth
#print axioms decreasing
#print axioms partialUpper
#print axioms envelope
#print axioms quadraticImpossible
end
end UniformBarrier
