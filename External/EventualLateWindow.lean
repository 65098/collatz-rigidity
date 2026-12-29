import EventualLate

/-! A bounded gap between low visits on every trajectory which starts low
and does not eventually avoid the finite low interval. -/
namespace EventualLate
open Finset FloorAtomTail Q3ShellCount CrossScale Clock24 MinOrdinary

theorem gap (N : ℕ) : ∃ K, ∀ b<N, ¬late N b → ∃ j, 0<j ∧ j≤K ∧ run b j<N := by
  have a : ∀ b : ℕ, ¬late N b → ∃ j, 0<j ∧ run b j<N := by
    intro b w
    have r : minimum (run b 1) < N := lt_of_not_ge fun e => w ⟨1,e⟩
    unfold minimum at r
    rw [←shifted] at r
    exact ⟨_,by omega,r⟩
  choose! j q using a
  exact ⟨(range N).sup j,fun b u w => ⟨_,(q b w).1,le_sup (mem_range.mpr u),(q b w).2⟩⟩

theorem recurrent (N : ℕ) :
    ∃ K, ∀ t b : ℕ, b<N → ¬late N b → ∃ i≤K, run b (t+i) < N := by
  obtain ⟨K,d⟩ := gap N
  refine ⟨K,?_⟩
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro b u w
    obtain ⟨j,p,l,v⟩ := d b u w
    by_cases a : t≤j
    · exact ⟨j-t,by omega,by rwa [Nat.add_sub_of_le a]⟩
    obtain ⟨i,m,e⟩ := ih (t-j) (by omega) _ v (fun g => w ((invariant N b j).mp g))
    rw [←shifted,←Nat.add_assoc,Nat.add_sub_of_le (by omega : j≤t)] at e
    exact ⟨i,m,e⟩

theorem window (N : ℕ) : ∃ H, ∀ h≥H, ∀ x∈box h, ready x →
    ∀ t≥5*(h+1), (late N x ↔ ∀ i≤h, N≤run x (t+i)) := by
  obtain ⟨H,q⟩ := uniform N
  obtain ⟨K,d⟩ := recurrent N
  refine ⟨max H K,?_⟩
  intro h l x b r t u
  constructor
  · intro w i _
    rw [shifted]
    exact ((q h (by omega) x b r t u).mpr w).trans (min_le _ _)
  intro w
  by_contra e
  obtain ⟨j,f,_,_,v⟩ := r
  have g : run x j<N := lt_of_not_ge fun z => e ⟨0,z.trans (f.1 _)⟩
  obtain ⟨m,y⟩ := mem_Ico.mp b
  have z := Q1HitClock.logBound ((Nat.two_pow_pos _).trans_le m) y
  have a : (100:ℝ)*j ≤ 482*(h+1:ℕ) := by
    linarith only [v.1,z,Nat.cast_nonneg (α:=ℝ) (h+1)]
  have s : 100*j ≤ 482*(h+1) := by exact_mod_cast a
  obtain ⟨i,k,p⟩ := d (t-j) _ g (fun g => e ((invariant N x j).mp g))
  rw [←shifted,←Nat.add_assoc,Nat.add_sub_of_le (by omega : j≤t)] at p
  exact p.not_ge (w i (by omega))

#print axioms gap
#print axioms recurrent
#print axioms window
end EventualLate
