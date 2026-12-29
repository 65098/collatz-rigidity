import TimedRows
namespace TimedProgression
open Finset TimedRows TimedMean TimedShift TimedClock
noncomputable section
variable {D B R N v : ℕ}

theorem ready : ∃ L : ℕ, ∀ D B R N : ℕ, D%2=1 → 0<B → L ≤ R →
    D ≤ 2^(R*R) → 32*2^(steps B R) ≤ N → Room D B R N := by
  obtain ⟨a,g⟩ := FuseTime.ready
  obtain ⟨L,h⟩ := exists_nat_gt (FuseWarm.K a+51)
  exact ⟨L+1,fun _ _ _ _ l z r u q =>
    ⟨l,⟨a,g,h.le.trans (Nat.cast_le.mpr (by omega))⟩,by omega,z,u,q⟩⟩

theorem lift {c : ℕ} (a : Room D B R N) (l : v<D) (J : ℕ)
    (m : N*D ≤ c*mass J (N*D)) (k : 1028*c ≤ B) :
    N ≤ 2*c*col J D N v := by
  have d : 0<D := by omega
  have p := a.big
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos p d)
  linarith only [Nat.mul_le_mul_left B m,Nat.mul_le_mul_left c (upper a l J),
    Nat.mul_le_mul_right (N*D) k]

theorem frequent : ∃ c L : ℕ, 0<c ∧ ∀ D B R N : ℕ, D%2=1 → 514*c ≤ B →
    L ≤ R → L ≤ N → D ≤ 2^(R*R) → 32*2^(steps B R) ≤ N →
    ∀ v<D, N ≤ c*col (limit (N*D)) D N v := by
  obtain ⟨c,L,p,m⟩ := positive
  obtain ⟨K,g⟩ := ready
  refine ⟨2*c,K+L,by omega,?_⟩
  intro D B R N h b r n d e v l
  have f : L ≤ N*D := (show L ≤ N by omega).trans
    (Nat.le_mul_of_pos_right _ (by omega))
  exact lift (g D B R N h (by omega) (by omega) d e) l _ (m _ f) (by omega)

theorem missing {c : ℕ} (a : Room D B R N) (l : v<D) (J : ℕ)
    (m : N*D+c*mass J (N*D) ≤ c*(N*D)) (k : 1028*c ≤ B) :
    N+2*c*col J D N v ≤ 2*c*N := by
  have d : 0<D := by omega
  have p := a.big
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos p d)
  linarith only [Nat.mul_le_mul_left B m,Nat.mul_le_mul_left c (lower a l J),
    Nat.mul_le_mul_right (N*D) k]

theorem gap (bad : ∃ x, 0<x ∧ ¬GateTest.Converges x) :
    ∃ c L : ℕ, 0<c ∧ ∀ D B R N : ℕ, D%2=1 → 514*c ≤ B →
    L ≤ R → L ≤ N → D ≤ 2^(R*R) → 32*2^(steps B R) ≤ N →
    ∀ v<D, ∀ J, N+c*col J D N v ≤ c*N := by
  obtain ⟨c,L,p⟩ := BoundaryDensity.both bad
  have pos : 0<c := by
    have := (p (L+1) (by omega)).2
    by_contra! e
    rw [show c=0 by omega,zero_mul] at this
    omega
  obtain ⟨K,g⟩ := ready
  refine ⟨2*c,K+L,by omega,?_⟩
  intro D B R N h b r n d e v l J
  have f : L ≤ N*D := (show L ≤ N by omega).trans
    (Nat.le_mul_of_pos_right _ (by omega))
  apply missing (g D B R N h (by omega) (by omega) d e) l J _ (by omega)
  have u := (p _ f).2
  rw [GridSpread.tallySum] at u
  apply (Nat.add_le_add_right u (c*mass J (N*D))).trans
  rw [←mul_add]
  apply Nat.mul_le_mul_left
  unfold mass
  rw [←sum_add_distrib]
  apply le_trans _ (show (∑ _ ∈ range (N*D), (1:ℕ)) ≤ N*D by simp)
  apply sum_le_sum
  intro i _
  unfold bit
  by_cases t : GridVisit.visits 32 J (N*D+i)
  · simp [GridVisit.sound safe t,t]
  · rw [if_neg t]
    split <;> omega

theorem sufficient (h : ∀ c L : ℕ, 0<c → ∃ D B R N v J : ℕ, D%2=1 ∧ 514*c ≤ B ∧
    L ≤ R ∧ L ≤ N ∧ D ≤ 2^(R*R) ∧ 32*2^(steps B R) ≤ N ∧ v<D ∧
    c*N < N+c*col J D N v) : ∀ x, 0<x → GateTest.Converges x := by
  intro x u
  by_contra e
  obtain ⟨c,L,p,g⟩ := gap ⟨x,u,e⟩
  obtain ⟨D,B,R,N,v,J,a,b,r,n,d,l,t,m⟩ := h c L p
  exact m.not_ge (g D B R N a b r n d l v t J)
#print axioms sufficient
end
end TimedProgression
