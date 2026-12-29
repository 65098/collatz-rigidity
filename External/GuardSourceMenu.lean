-- Lean 4.30.0-rc2. No charge for choosing a different list at every incoming residue.
import GuardSourceCheap
namespace GuardSourceMenu
open GuardSourceLock GuardSourceBinomial GuardSourceCheap LockGoal Clock24 Classical Filter
noncomputable section

def Menu (S : Finset ℕ) (m n r K : ℕ) :=
  ∃ side≤1, ∃ A : Finset ℕ, A.card≤K ∧
    ∀ x∈S, x%2^m=r → odds (x+side) (m+n)∈A

theorem atPrefix {S : Finset ℕ} {m n r K : ℕ} (p : Menu S m n r K) :
    ((children S m n r).card:ℝ) ≤ 2^n*((K:ℝ)*cost n) := by
  obtain ⟨d,_,A,v,l⟩ := p
  let U := fun k => S.filter fun x => odds (x+d) (m+n)=k
  have b : children S m n r ⊆ A.biUnion (fun k => children (U k) m n r) := by
    intro y a
    obtain ⟨e,t⟩ := Finset.mem_filter.mp a
    obtain ⟨x,g,rfl⟩ := Finset.mem_image.mp e
    refine Finset.mem_biUnion.mpr ⟨_,l x g ?_,Finset.mem_filter.mpr
      ⟨Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨g,rfl⟩),t⟩⟩
    rwa [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (Nat.le_add_right m n))] at t
  have f (k : ℕ) (_ : k∈A) : ((children (U k) m n r).card:ℝ)≤2^n*cost n := by
    have g : Predict (U k) m n d (fun _ => k) := fun x e => (Finset.mem_filter.mp e).2
    exact (Nat.cast_le.mpr (GuardSourceLock.count g r)).trans (fair _ _)
  have w := Finset.sum_le_sum f
  rw [Finset.sum_const,nsmul_eq_mul,← Nat.cast_sum] at w
  apply (Nat.cast_le.mpr ((Finset.card_le_card b).trans Finset.card_biUnion_le)).trans
  apply w.trans
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr v)
    (by unfold cost;positivity)) (by positivity)

theorem adaptive {S : Finset ℕ} {m n K : ℕ} {c : ℝ}
    (g : Chain S m c) (p : ∀ r∈LockBudget.residues S m, Menu S m n r K) :
    Chain S (m+n) (c*((K:ℝ)*cost n)) :=
  g.fork (by unfold cost;positivity) fun r l => atPrefix (p r l)

theorem mixed {S : Finset ℕ} {m n : ℕ} {c d : ℝ}
    (g : Chain S m c) (v : 0≤d)
    (w : ∀ r∈LockBudget.residues S m,
      (∃ K, Menu S m n r K ∧ (K:ℝ)*cost n≤d) ∨
      (∃ (A : Finset ℕ) (C : ℕ → Finset ℕ) (u : ℕ → ℝ),
       (∀ i∈A, 0≤u i) ∧ (∀ x∈S, x%2^m=r → 1≤∑ i∈A, if x∈C i then u i else 0) ∧
       (∀ i∈A, LockBudget.Locks (C i) m (m+n)) ∧ (∑ i∈A, u i)≤2^n*d)) :
    Chain S (m+n) (c*d) := by
  apply g.fork v
  intro r p
  rcases w r p with ⟨_,a,b⟩|⟨A,C,u,f,l,j,t⟩
  · exact (atPrefix a).trans (mul_le_mul_of_nonneg_left b (by positivity))
  exact (localRate A C u f l j).trans t

theorem optimal (h : ℕ) (b : ℝ) :
    Cheap h b ↔ ((core h).card:ℝ)/2^(h+1)≤b := by
  constructor
  · rintro ⟨A,C,L,w,p,q,s,g,u⟩
    exact (LockCover.bound A (core h) C L w p q s g).trans u
  intro e
  have s : core h⊆Finset.range (2^(h+1)) := by
    intro x v
    have := (Finset.mem_filter.mp (Finset.mem_filter.mp v).1).1
    rwa [pow_succ']
  refine ⟨core h,fun x => {x},fun _ => h+1,fun _ => 1,by intros;norm_num,?_,?_,?_,?_⟩
  · intro x v; simp [v]
  · exact fun i v => Finset.singleton_subset_iff.mpr (s v)
  · intro i _
    have u : LockBudget.Locks {i} 0 (h+1) := by
      intro x a y b _
      simp only [Finset.mem_singleton] at a b
      rw [a,b]
    simpa using LockBudget.Chain.lock LockBudget.Chain.zero u (Nat.zero_le _)
  rwa [Finset.sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one]
#print axioms adaptive
#print axioms mixed
#print axioms optimal
end
end GuardSourceMenu
