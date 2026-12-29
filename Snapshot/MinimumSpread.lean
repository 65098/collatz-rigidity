import LateGap
namespace MinimumSpread
open CrossScale Clock24 ChargeLanding OddCharge
-- Two short odd inverse branches suffice to link the section to the list.
theorem lift {v b d s : Nat} (p : v%2=1) (q : v%3≠0)
    (e : run v d=b) (o : odds v d+1=s) :
    ∃ y f, y%2=1 ∧ (f=1 ∨ f=2) ∧ run y f=v ∧ odds y f=1 ∧
      run y (f+d)=b ∧ odds y (f+d)=s := by
  have aux : ∃ y f, y%2=1 ∧ (f=1 ∨ f=2) ∧ run y f=v ∧ odds y f=1 := by
    by_cases a : v%3=2
    · let y := (2*v-1)/3
      have j : y%2=1 := by unfold y;omega
      refine ⟨y,1,j,.inl rfl,?_,by simp [odds,run,j]⟩
      simp only [run,T,j]; unfold y; split <;> omega
    · let y := (4*v-1)/3
      have j : y%2=1 := by unfold y;omega
      have h : run y 1=2*v := by simp only [run,T,j]; unfold y; split <;> omega
      refine ⟨y,2,j,.inr rfl,?_,?_⟩
      · rw [run,h]; simp [T]
      · rw [odds,h];simp [odds,run,j]
  obtain ⟨y,f,a,c,r,k⟩ := aux
  exact ⟨y,f,a,c,r,k,by rw [shifted,r,e],by rw [splitOdds,r,k];omega⟩

-- Integer version of converting an atom cap to the number of occupied cells.
theorem occupied (f : Nat → Nat) (S C A M : Nat) (p : 0<A)
    (cap : ∀ j<M, S*f j ≤ C*A) (large : A ≤ bill f M) : S ≤ M*C := by
  have h := HubVariance.mono (fun j => S*f j) (fun _ => C*A) M cap
  rw [TripleAverage.scale,SpineMass.flat,← Nat.mul_assoc] at h
  exact Nat.le_of_mul_le_mul_right (Nat.le_trans (Nat.mul_le_mul_left S large) h) p

#print axioms lift
#print axioms occupied
end MinimumSpread
