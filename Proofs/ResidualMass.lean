import Proofs.ShellBridge

namespace WordClasses
open CrossScale WordCover OptimalShell FoldShell OddCharge HeightGain
open Classical

def temporary (N d x : Nat) :=
  (∃ j, run x j=1) ∧ ∃ i, d≤i ∧ 2*N < run x i

theorem residualSplit (N d : Nat) (h : 0<N) :
    MultiCover.tail N d N N = sum live N N +
      bill (fun i => bit (temporary N d (N+i))) N := by
  rw [← OptimalShell.count N d h,sum,← TripleAverage.add]
  apply Competition.sumEq
  intro i _
  by_cases p : ∃ j, run (N+i) j=1
  · rw [escape _ _ _ h (by omega) p]
    simp [live,temporary,p]
  · have no : ¬ Won N d (N+i) := by
      intro a
      obtain ⟨j,e,_⟩ := (optimal _ _ _ h (by omega)).mp a
      exact p ((reach _ _).mpr ⟨j,e⟩)
    simp [live,temporary,bit,p,no]

theorem eventual (N B : Nat) (h : 0<N) :
    ∃ D, ∀ d≥D, ∀ i<B, ¬ temporary N d (N+i) := by
  induction B with
  | zero => exact ⟨0,fun _ _ i g => by omega⟩
  | succ n ih =>
    obtain ⟨D,q⟩ := ih
    by_cases p : ∃ j, run (N+n) j=1
    · obtain ⟨j,e⟩ := p
      refine ⟨D+j,?_⟩
      intro d hd i hi
      by_cases a : i=n
      · subst i
        rintro ⟨_,r,l,g⟩
        have s : Safe (2*N) (run (N+n) j) := by
          rw [e]
          exact ⟨0,rfl,by intro t ht; rw [show t=0 by omega,run]; omega⟩
        have z := frontAll (by omega) s (r-j)
        rw [← Clock24.shifted,Nat.add_sub_of_le (by omega : j≤r)] at z
        exact Nat.not_le_of_lt g ((ExitSieve.step _ _ (by omega)).mp z).1
      · exact q d (by omega) i (by omega)
    · refine ⟨D,?_⟩
      intro d hd i hi
      by_cases a : i=n
      · subst i; exact fun t => p t.1
      · exact q d hd i (by omega)

theorem stabilizes (N : Nat) (h : 0<N) :
    ∃ D, ∀ d≥D, MultiCover.tail N d N N = sum live N N := by
  obtain ⟨D,q⟩ := eventual N N h
  refine ⟨D,fun d hd => ?_⟩
  rw [residualSplit N d h]
  have z : bill (fun i => bit (temporary N d (N+i))) N = bill (fun _ => 0) N := by
    apply Competition.sumEq
    intro i hi
    simp [bit,q d hd i hi]
  rw [z,Competition.empty,Nat.add_zero]

theorem smallLarge (l : List Key) (P : Key → Prop) (f : Key → Nat) (T : Nat) :
    T * total l (fun k => bit (P k) * f k) ≤
    T^2 * total l (fun k => bit (P k ∧ f k < T)) +
    total l (fun k => bit (P k ∧ T ≤ f k) * (f k)^2) := by
  induction l with
  | nil => simp [total]
  | cons k l ih =>
    have r : T*(bit (P k)*f k) ≤ T^2 * bit (P k ∧ f k < T) +
        bit (P k ∧ T ≤ f k) * (f k)^2 := by
      by_cases p : P k
      · by_cases a : f k < T
        · simpa [bit,p,a,Nat.not_le_of_lt a,Nat.pow_two] using
            Nat.mul_le_mul_left T (Nat.le_of_lt a)
        · simpa [bit,p,a,Nat.le_of_not_lt a,Nat.pow_two] using
            Nat.mul_le_mul_right (f k) (Nat.le_of_not_lt a)
      · simp [bit,p]
    simp only [total,Nat.mul_add] at ih ⊢
    omega

theorem uncoveredThreshold (d b B H T : Nat) (w : Nat → Nat) :
    T * weight b B (part (fun x => ¬certified b B H d x) w) ≤
    T^2 * total (keys d b B) (fun k => bit (¬marked d b B H k ∧ mass d b B w k < T)) +
    total (keys d b B) (fun k => bit (¬marked d b B H k ∧ T ≤ mass d b B w k) *
      (mass d b B w k)^2) := by
  have h := smallLarge (keys d b B) (fun k => ¬marked d b B H k) (mass d b B w) T
  rw [uncoveredMass] at h
  exact h

end WordClasses
