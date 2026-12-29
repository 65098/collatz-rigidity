-- Lean 4.30.0-rc2. Conditional binomial extension on either arm, then exact locks.
import GuardSourceBinomial
import LockGoal
namespace GuardSourceLock
open GuardSourceBinomial LockBudget Clock24 Classical
noncomputable section

def cost (n : ℕ) : ℝ := ((n+1:ℕ):ℝ)^(-(1/2:ℝ))

def Predict (S : Finset ℕ) (m n side : ℕ) (f : ℕ → ℕ) :=
  ∀ x∈S, odds (x+side) (m+n)=f (x%2^m)

def children (S : Finset ℕ) (m n r : ℕ) :=
  (residues S (m+n)).filter fun x => x%2^m=r

theorem count {S : Finset ℕ} {m n side : ℕ} {f : ℕ → ℕ} (v : Predict S m n side f) (r : ℕ) :
    (children S m n r).card ≤ n.choose (f r-odds (r+side) m) := by
  let Q := (Finset.range (2^n)).filter fun t => delta (r+side) m n t=f r-odds (r+side) m
  have e : Q.card=n.choose (f r-odds (r+side) m) := by
    simpa [Q] using exactCount (r+side) m n (f r-odds (r+side) m)
  rw [← e]
  apply Finset.card_le_card_of_injOn (fun x => x/2^m)
  · intro y z
    obtain ⟨u,g⟩ := Finset.mem_filter.mp z
    obtain ⟨x,b,rfl⟩ := Finset.mem_image.mp u
    have l := Nat.mod_lt x (Nat.two_pow_pos (m+n))
    have d := Nat.mod_mod_of_dvd x (Nat.pow_dvd_pow 2 (Nat.le_add_right m n))
    apply Finset.mem_filter.mpr
    constructor
    · apply Finset.mem_range.mpr
      apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
      rwa [mul_comm,← pow_add]
    unfold delta
    rw [show r+side+2^m*(x%2^(m+n)/2^m)=x%2^(m+n)+side by
      rw [Nat.add_right_comm,← g,Nat.mod_add_div]]
    have a := (DeepFork.shadow (x%2^(m+n)+side) (x/2^(m+n)) (m+n)).1
    rw [Nat.add_right_comm,Nat.mod_add_div] at a
    rw [← a,v x b,d.symm,g]
  intro x a y b u
  have w := (Finset.mem_filter.mp a).2.trans (Finset.mem_filter.mp b).2.symm
  change x/2^m=y/2^m at u
  have g := Nat.mod_add_div x (2^m)
  rw [w,u,Nat.mod_add_div] at g
  exact g.symm

theorem grow {S : Finset ℕ} (m n : ℕ) (c : ℝ)
    (u : ∀ r∈residues S m, ((children S m n r).card:ℝ)≤c) :
    ((residues S (m+n)).card:ℝ)≤(residues S m).card*c := by
  have s : residues S (m+n) ⊆ (residues S m).biUnion (children S m n) := by
    intro x g
    obtain ⟨y,v,rfl⟩ := Finset.mem_image.mp g
    exact Finset.mem_biUnion.mpr ⟨_,Finset.mem_image_of_mem _ v,Finset.mem_filter.mpr
      ⟨Finset.mem_image_of_mem _ v,Nat.mod_mod_of_dvd y (Nat.pow_dvd_pow 2 (Nat.le_add_right m n))⟩⟩
  have z := Finset.sum_le_sum u
  rw [Finset.sum_const,nsmul_eq_mul,← Nat.cast_sum] at z
  exact (Nat.cast_le.mpr ((Finset.card_le_card s).trans Finset.card_biUnion_le)).trans z

inductive Chain (S : Finset ℕ) : ℕ → ℝ → Prop where
  | base {m L : ℕ} (g : LockBudget.Chain S m L) : Chain S m (1/2^L)
  | fork {m n : ℕ} {c d : ℝ} (g : Chain S m c) (p : 0≤d)
      (f : ∀ r∈residues S m, ((children S m n r).card:ℝ)≤2^n*d) :
      Chain S (m+n) (c*d)

theorem Chain.predict {S : Finset ℕ} {m n side : ℕ} {c : ℝ} {f : ℕ → ℕ}
    (g : Chain S m c) (p : Predict S m n side f) : Chain S (m+n) (c*cost n) := by
  apply Chain.fork g (by unfold cost;positivity)
  exact fun r _ => (Nat.cast_le.mpr (count p r)).trans (fair _ _)

theorem Chain.lock {S : Finset ℕ} {m n : ℕ} {c : ℝ}
    (g : Chain S m c) (p : Locks S m (m+n)) : Chain S (m+n) (c/2^n) := by
  rw [div_eq_mul_one_div]
  apply Chain.fork g (by positivity)
  intro r _
  rw [mul_one_div,div_self (by positivity)]
  apply Nat.cast_le_one.mpr
  apply Finset.card_le_one.mpr
  intro x a y b
  obtain ⟨e,v⟩ := Finset.mem_filter.mp a
  obtain ⟨t,w⟩ := Finset.mem_filter.mp b
  obtain ⟨X,i,rfl⟩ := Finset.mem_image.mp e
  obtain ⟨Y,j,rfl⟩ := Finset.mem_image.mp t
  have u := Nat.pow_dvd_pow 2 (Nat.le_add_right m n)
  rw [Nat.mod_mod_of_dvd _ u] at v w
  exact p X i Y j (v.trans w.symm)

theorem budget {S : Finset ℕ} {H : ℕ} {c : ℝ} (g : Chain S H c) :
    ((residues S H).card:ℝ)≤2^H*c := by
  induction g with
  | @base m L b =>
    rw [mul_one_div,le_div_iff₀ (by positivity)]
    exact_mod_cast LockBudget.budget b
  | @fork m n c d g p f ih =>
    apply (grow m n _ f).trans
    apply (mul_le_mul_of_nonneg_right ih (mul_nonneg (by positivity : (0:ℝ)≤2^n) p)).trans
    rw [pow_add];exact le_of_eq (by ring)

theorem bound {S : Finset ℕ} {H : ℕ} {c : ℝ} (g : Chain S H c)
    (l : S⊆Finset.range (2^H)) : (S.card:ℝ)≤2^H*c := by
  have a : S⊆residues S H := fun x v => Finset.mem_image.mpr
    ⟨x,v,Nat.mod_eq_of_lt (Finset.mem_range.mp (l v))⟩
  exact (Nat.cast_le.mpr (Finset.card_le_card a)).trans (budget g)

#print axioms count
#print axioms bound
end
end GuardSourceLock
