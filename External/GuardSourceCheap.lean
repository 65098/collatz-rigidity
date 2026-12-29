-- Lean 4.30.0-rc2. Local fractional class lists can depend on the entire incoming prefix.
import GuardSourceLock
namespace GuardSourceCheap
open GuardSourceLock LockGoal Filter Classical
noncomputable section

theorem localRate {S : Finset ℕ} {m n r : ℕ} {α : Type*}
    (A : Finset α) (C : α → Finset ℕ) (w : α → ℝ)
    (pos : ∀ i∈A, 0≤w i)
    (cover : ∀ x∈S, x%2^m=r → 1≤∑ i∈A, if x∈C i then w i else 0)
    (lock : ∀ i∈A, LockBudget.Locks (C i) m (m+n)) :
    ((children S m n r).card:ℝ)≤∑ i∈A, w i := by
  let U := (S.filter fun x => x%2^m=r)
  let T := fun i => LockBudget.residues (U ∩ C i) (m+n)
  have l (i) (a : i∈A) : (T i).card≤1 := by
    apply Finset.card_le_one.mpr
    intro x e y f
    obtain ⟨X,g,rfl⟩ := Finset.mem_image.mp e
    obtain ⟨Y,h,rfl⟩ := Finset.mem_image.mp f
    obtain ⟨u,b⟩ := Finset.mem_inter.mp g
    obtain ⟨v,c⟩ := Finset.mem_inter.mp h
    exact lock i a X b Y c ((Finset.mem_filter.mp u).2.trans (Finset.mem_filter.mp v).2.symm)
  have p (y : ℕ) (e : y∈children S m n r) : 1≤∑ i∈A, if y∈T i then w i else 0 := by
    obtain ⟨u,g⟩ := Finset.mem_filter.mp e
    obtain ⟨x,b,rfl⟩ := Finset.mem_image.mp u
    rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (Nat.le_add_right m n))] at g
    apply (cover x b g).trans
    apply Finset.sum_le_sum
    intro i a
    by_cases z : x∈C i
    · have y : x%2^(m+n)∈T i :=
        Finset.mem_image_of_mem _ (Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨b,g⟩,z⟩)
      simp [z,y]
    rw [if_neg z];split <;> simp [pos i a]
  have v := Finset.sum_le_sum p
  rw [Finset.sum_const,nsmul_eq_mul,mul_one,Finset.sum_comm] at v
  apply v.trans
  apply Finset.sum_le_sum
  intro i a
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  have d : ((children S m n r).filter fun y => y∈T i).card≤1 :=
    (Finset.card_le_card (show _ ⊆ T i from fun x b => (Finset.mem_filter.mp b).2)).trans (l i a)
  exact mul_le_of_le_one_left (pos i a) (by exact_mod_cast d)

def Local (S : Finset ℕ) (m n : ℕ) (d : ℝ) :=
  ∀ r∈LockBudget.residues S m, ∃ (A : Finset ℕ) (C : ℕ → Finset ℕ) (w : ℕ → ℝ),
    (∀ i∈A, 0≤w i) ∧ (∀ x∈S, x%2^m=r → 1≤∑ i∈A, if x∈C i then w i else 0) ∧
    (∀ i∈A, LockBudget.Locks (C i) m (m+n)) ∧ (∑ i∈A, w i)≤2^n*d

theorem extend {S : Finset ℕ} {m n : ℕ} {c d : ℝ}
    (g : Chain S m c) (v : 0≤d) (u : Local S m n d) : Chain S (m+n) (c*d) := by
  apply g.fork v
  intro r p
  obtain ⟨A,C,w,a,b,l,t⟩ := u r p
  exact (localRate A C w a b l).trans t

theorem cheap {h : ℕ} {c : ℝ} (g : Chain (core h) (h+1) c) : Cheap h c := by
  have s : core h⊆Finset.range (2^(h+1)) := by
    intro x e
    have v := (Finset.mem_filter.mp (Finset.mem_filter.mp e).1).1
    rwa [pow_succ']
  refine ⟨core h,fun x => {x},fun _ => h+1,fun _ => 1,by intros;norm_num,?_,?_,?_,?_⟩
  · intro x v
    simp [v]
  · intro i e
    exact Finset.singleton_subset_iff.mpr (s e)
  · intro i _
    have u : LockBudget.Locks {i} 0 (h+1) := by
      intro x a y b _
      simp only [Finset.mem_singleton] at a b
      rw [a,b]
    simpa using LockBudget.Chain.lock LockBudget.Chain.zero u (Nat.zero_le _)
  rw [Finset.sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one,div_le_iff₀ (by positivity),mul_comm c]
  exact bound g s

theorem sufficient {b : ℕ → ℝ} (s : Summable b)
    (u : ∀ᶠ h in atTop, Chain (core h) (h+1) (b h)) : CollatzGoal.FinalBound :=
  LockGoal.sufficient s (u.mono fun _ p => cheap p)
#print axioms localRate
#print axioms cheap
#print axioms sufficient
end
end GuardSourceCheap
