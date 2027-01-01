import IslandFixed
namespace B2Island
open CrossScale GateTest IslandFinite

theorem finiteDepth (g : ∀ x, 0 < x → Converges x) (N : ℕ) :
    ∃ D, ∀ t < N, 0<t → ∃ i ≤ D, ∃ j ≤ D, run (2*t) i = run (2*t+1) j := by
  induction N with
  | zero => exact ⟨0, fun _ h => by omega⟩
  | succ n ih =>
    obtain ⟨D,h⟩ := ih
    by_cases p : n=0
    · exact ⟨D,fun _ _ _ => by omega⟩
    obtain ⟨i,hi⟩ := g (2*n) (by omega)
    obtain ⟨j,hj⟩ := g (2*n+1) (by omega)
    refine ⟨D+i+j,?_⟩
    intro t l r
    by_cases e : t=n
    · subst t
      exact ⟨i,by omega,j,by omega,hi.trans hj.symm⟩
    obtain ⟨a,u,b,v,w⟩ := h t (by omega) r
    exact ⟨a,by omega,b,by omega,w⟩

theorem vanishes (g : ∀ x, 0 < x → Converges x) (m : ℕ) :
    ∃ D, ∀ d ≥ D, ∀ r, count r m d = 0 := by
  obtain ⟨D,h⟩ := finiteDepth g (2*2^m)
  refine ⟨D,?_⟩
  intro d l r
  have z : ∀ t < 2*2^m, ¬test r m d t := by
    intro t a u
    have := Nat.two_pow_pos m
    have := u.1
    obtain ⟨i,b,j,c,e⟩ := h t a (by omega)
    exact u.2.1 i (b.trans l) j (c.trans l) e
  clear h
  letI : DecidablePred (test r m d) := by
    intro t
    unfold test separate IslandGap.Wide
    infer_instance
  unfold count
  generalize 2*2^m = n at z ⊢
  induction n with
  | zero => rfl
  | succ n ih =>
    change _ + (if test r m d n then 1 else 0) = 0
    rw [if_neg (z _ (Nat.lt_succ_self _)),Nat.add_zero]
    exact ih (fun t p => z t (by omega))

theorem fixedThreshold (K : ℕ) :
    (∀ x, 0 < x → Converges x) ↔
      ∃ C H, ∀ m ≥ H, ∃ d, m^2*count K m d ≤ C*2^m := by
  constructor
  · intro g
    refine ⟨0,0,?_⟩
    intro m _
    obtain ⟨d,h⟩ := vanishes g m
    exact ⟨d,by simp [h d le_rfl K]⟩
  rintro ⟨C,H,b⟩
  exact wideSufficient _ (IslandFixed.small K) C H b
#print axioms finiteDepth
#print axioms vanishes
#print axioms fixedThreshold
end B2Island
