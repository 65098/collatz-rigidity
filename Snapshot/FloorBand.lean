import FloorUnion
namespace FloorBand
open FloorUnion CrossScale Clock24 OddCharge FoldShell WordCover WordClasses CentralSupport
open Classical

def Core (Y n x : Nat) := ¬Below Y x ∧ run x n < Y

theorem span {Y n y i j : Nat} (a : Core Y n (run y i))
    (b : Core Y n (run y j)) (_l : i≤j) : j<i+n := by
  apply Nat.lt_of_not_ge
  intro e
  apply b.1
  exact ⟨_,a.2,j-(i+n),by rw [← shifted,← shifted,← Nat.add_assoc,Nat.add_sub_of_le e]⟩

theorem noReturn {Y n x : Nat} (a : Core Y n x) (i : Nat)
    (h : run x i=x) : i=0 := by
  have q (j : Nat) : run x (j*i)=x := by
    induction j with
    | zero => simp [run]
    | succ j ih => rw [Nat.succ_mul,shifted,ih,h]
  have b := span (y:=x) (i:=0) (j:=n*i) a (by rwa [q]) (Nat.zero_le _)
  by_cases z : i=0
  · exact z
  · have := Nat.mul_le_mul_left n (show 1≤i by omega)
    rw [Nat.mul_one] at this;omega

theorem coef (k : Nat) :
    20^k*(1+9*k)*3^(5*k) ≤ 10*19^k*2^(9*k) := by
  rw [Nat.pow_mul,Nat.pow_mul]
  have t (i : Nat) :
      (1+9*i)*(20*3^5)^i ≤ 10*(19*2^9)^i := by
    induction i with
    | zero => decide
    | succ i ih =>
      by_cases a : i=0
      · subst i;decide
      have e : (1+9*(i+1))*(20*3^5) ≤ (1+9*i)*(19*2^9) := by omega
      rw [Nat.pow_succ,Nat.pow_succ (19*2^9),← Nat.mul_assoc,Nat.mul_right_comm,
        ← Nat.mul_assoc 10]
      apply Nat.le_trans (Nat.mul_le_mul_right _ e)
      rw [Nat.mul_right_comm]
      exact Nat.mul_le_mul_right _ ih
  have r := t k
  rw [Nat.mul_pow,Nat.mul_pow,← Nat.mul_assoc,Nat.mul_comm (1+9*k),← Nat.mul_assoc 10] at r
  exact r

theorem radiusCost (k d : Nat) (g : 9*k≤d) :
    20^k*(radius d k + radius d k*(9*k)) ≤ 20*(19^k*2^d) := by
  have a := Nat.mul_le_mul_right (2^(d+1-9*k)) (coef k)
  rw [Nat.mul_assoc (10*19^k),← Nat.pow_add,Nat.add_sub_of_le (by omega),Nat.pow_succ] at a
  apply Nat.le_trans _ (Nat.le_trans a _)
  · unfold radius
    rw [show ∀ w : Nat, w+w*(9*k)=(1+9*k)*w from fun w => by rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm w]]
    exact Nat.le_of_eq (by ac_rfl)
  · rw [show 20=10*2 by decide]
    exact Nat.le_of_eq (by ac_rfl)

noncomputable def lost (d k : Nat) :=
  sum (fun x => bit (¬Core (radius d k) (9*k) x)) (2^d) (2^d)

theorem loss (k d : Nat) (g : 9*k≤d) :
    20^k * lost d k ≤ 22*(19^k*2^d) := by
  have a := sparse (radius d k) k d g
  have b := tail k d g
  have c := radiusCost k d g
  apply Nat.le_trans _ (Nat.le_trans (Nat.add_le_add a b) (by omega))
  rw [← Nat.mul_add]
  apply Nat.mul_le_mul_left
  unfold lost small sum
  rw [← TripleAverage.add]
  apply HubVariance.mono
  intro i h
  by_cases r : 5*k≤odds (2^d+i) (9*k)
  · simp [bit,r];split <;> split <;> omega
  · have v : 2^d+i<2^(9*k)*2^(d+1-9*k) := by
      rw [← Nat.pow_add,Nat.add_sub_of_le (by omega),Nat.pow_succ];omega
    have p : run (2^d+i) (9*k)<radius d k :=
      Nat.lt_of_lt_of_le (ClockResidue.blockBound _ _ _ v)
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<3) (by omega)))
    simp [Core,p]

theorem decay (k : Nat) : (k+19)*19^k ≤ 19*20^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ,Nat.pow_succ 20,← Nat.mul_assoc 19,← Nat.mul_assoc (k+1+19),Nat.mul_right_comm]
    exact Nat.le_trans (Nat.mul_le_mul_right _ (show (k+1+19)*19≤(k+19)*20 by omega))
      (by rw [Nat.mul_right_comm];exact Nat.mul_le_mul_right _ ih)

def steps (c : Nat) := 1672*c+1

theorem rare (c d : Nat) (p : 9*steps c≤d) : 4*c * lost d (steps c) ≤ 2^d := by
  let k := steps c
  have a := Nat.mul_le_mul_right (2^d) (decay k)
  have b := Nat.mul_le_mul_left (4*c) (loss k d p)
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by decide : 0<20) : 0<20^k)
  rw [Nat.mul_left_comm]
  apply Nat.le_trans b
  rw [← Nat.mul_assoc (4*c)]
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0<19)
  rw [← Nat.mul_assoc 19,← Nat.mul_assoc 19]
  rw [← Nat.mul_assoc 19 (20^k)]
  apply Nat.le_trans _ a
  rw [Nat.mul_assoc (k+19)]
  apply Nat.mul_le_mul_right
  unfold k steps;omega

noncomputable def picked (c d : Nat) (v : Key) :=
  if ∃ i<2^d, Core (radius d (steps c)) (9*steps c) (2^d+i) ∧ key d (2^d+i)=v
  then center c d v else 0

theorem keep (c d : Nat) (p : 9*steps c ≤ d)
    (h : 2^d ≤ c * sum live (2^d) (2^d)) :
    2^d ≤ 4*c * count d (2^d) (picked c d) := by
  have q : count d (2^d) (center c d) ≤ count d (2^d) (picked c d) + lost d (steps c) := by
    unfold count lost sum
    rw [← TripleAverage.add]
    apply HubVariance.mono
    intro i hi
    by_cases a : Core (radius d (steps c)) (9*steps c) (2^d+i)
    · rw [picked,if_pos ⟨i,hi,a,rfl⟩]
      exact Nat.le_add_right _ _
    · simp only [bit,if_pos a]
      exact Nat.le_trans (centerBound _ _ _) (by omega)
  have pos : 0<d := by unfold steps at p;omega
  have l := concentration c d _ pos h
  have b := Nat.mul_le_mul_left (4*c) q
  rw [Nat.mul_add] at b
  have t := rare c d p
  rw [Nat.mul_assoc] at l t b ⊢
  simp only [Nat.mul_assoc] at b
  omega

theorem necessary (c d : Nat) (p : 9*steps c ≤ d)
    (h : 2^d ≤ c * sum live (2^d) (2^d)) :
    3^d ≤ (51*(4*c))^3 * weight d (2^d) (picked c d) := by
  have a (v : Key) : picked c d v ≤ 1 := by
    unfold picked
    split
    · exact centerBound _ _ _
    · omega
  have u := uniform d (2^d) (51*(4*c)) _ a
  have r := Nat.mul_le_mul_left (51*3^d) (keep c d p h)
  rw [← Nat.mul_assoc,Nat.mul_right_comm 51 (3^d) (4*c)] at r
  have t := Nat.le_of_mul_le_mul_right (Nat.le_trans r u)
    (Nat.pow_pos (by decide : 0<2))
  omega

def Test (Y n J x : Nat) :=
  (∀ y<Y, ∀ i≤J, run y i≠x) ∧ run x n<Y

noncomputable def window (c d J H : Nat) :=
  weight d (2^d) (fun v =>
    if cost d v.2 ≤ 2*c*d ∧
       ∃ i<2^d, Test (radius d (steps c)) (9*steps c) J (2^d+i) ∧ key d (2^d+i)=v
    then miss H v.1 else 0)

theorem comparison (c d J H : Nat) :
    weight d (2^d) (picked c d) ≤ window c d J H := by
  unfold window CentralSupport.weight
  generalize keys d (2^d) (2^d) = l
  induction l with
  | nil => exact Nat.le_refl _
  | cons v l ih =>
    rw [total,total]
    apply Nat.add_le_add _ ih
    apply Nat.mul_le_mul_right
    unfold picked center
    split
    · rename_i a
      obtain ⟨i,b,q,e⟩ := a
      split
      · rename_i h
        simp only
        rw [if_pos ⟨h,i,b,⟨fun y g j _ t => q.1 ⟨y,g,j,t⟩,q.2⟩,e⟩]
        exact FoldShell.dom _ _
      · exact Nat.zero_le _
    · exact Nat.zero_le _

#print axioms span
#print axioms noReturn
#print axioms loss
#print axioms keep
#print axioms necessary
#print axioms comparison
end FloorBand
