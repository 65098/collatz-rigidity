import ExitStrip
namespace ExitRecord
open GateTest GuardArmStrip Filter InverseExit Clock24 CrossScale WordCover
open FloorVisits ChargeLanding OddCharge PrimitiveRoots FloorUnion Classical
noncomputable section

theorem few {u A q : ℕ} (p : hit u A q) : q≤A/2+1 := by
  obtain ⟨a,t,f,rfl⟩ := p
  rw [← billOdd]
  have eq : (fun i => run u i%2)=(fun i => bit (ChargeLanding.active u i)) := by
    funext i;simp only [bit,ChargeLanding.active];split <;> omega
  rw [eq]
  apply cover _ (fun j i => run u i=2*j+1)
  · intro i d g
    have o : run u i%2=1 := g
    have k : run u i≤A := le_of_not_gt fun l => f.2.2 i d ⟨l,o⟩
    exact ⟨run u i/2,by omega,by omega⟩
  · intro _ _ i e j g x y
    rcases lt_trichotomy i j with d|d|d
    · exact False.elim (noRepeat f d g (x.trans y.symm))
    · exact d
    · exact False.elim (noRepeat f d e (y.trans x.symm))

theorem ceiling {A K x a : ℕ} (p : 3≤A) (k : A≤K) (f : Bill A.sqrt A K x a) :
    A<x^2 := by
  by_contra! n
  have y := Nat.le_sqrt.mpr (by simpa [pow_two] using n : x*x≤A)
  obtain ⟨z,i,t,d,q,e⟩ := f
  have w : i=0 := by
    by_contra! l
    have := d.2.2 0 (by omega)
    rw [run] at this;omega
  subst i;rw [odds,zero_add] at e
  have := few (show hit z A K from ⟨a,t,q,e⟩)
  omega

def Unseen (B x : ℕ) := ∀ A≥B, ∀ K≥A, ∀ a,
    ¬ Bill A.sqrt A K x a ∧ ¬ Bill A.sqrt A K (x+1) a
theorem invisible {B x : ℕ} (z : 3≤B) (g : (x+1)^2≤B) : Unseen B x := by
  intro A l K v a
  have p : x^2≤(x+1)^2 := Nat.pow_le_pow_left (Nat.le_succ x) 2
  exact ⟨fun f => by have := ceiling (z.trans l) v f;omega,
    fun f => by have := ceiling (z.trans l) v f;omega⟩

def outside (T L B : ℕ) := ∑ h ∈ Finset.range (T+2),
  (tally (fun x => (2^h≤x ∧ Strip T L x) ∧ Unseen B x) (2*2^h) : ℝ)/2^h

theorem misses {H B T : ℕ} (g : 3≤B) (p : (2^H)^2≤B) (l : H≤T+2) (L : ℕ) :
    mass T L H≤outside T L B := by
  unfold mass outside
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono l) (fun _ _ _ => by positivity))
  apply Finset.sum_le_sum
  intro h w
  have u : 2*2^h ≤ 2^H := by rw [←pow_succ'];exact Nat.pow_le_pow_right (by decide) (Finset.mem_range.mp w)
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  unfold tally
  apply HubVariance.mono
  intro x e
  have d := invisible (x:=x) g ((Nat.pow_le_pow_left (by omega : x+1≤2^H) 2).trans p)
  simp [d]

theorem escape (bad : ∃ x, 0<x ∧ ¬Converges x) (C : ℝ) :
    ∃ B₀, ∀ᶠ T in atTop, ∀ B≥B₀, ∀ L, C<outside T L B := by
  obtain ⟨H,a⟩ := persistent bad C
  refine ⟨max 3 ((2^H)^2),?_⟩
  filter_upwards [a,eventually_ge_atTop H] with T h g
  intro B l L
  exact (h L).trans_le (misses (by omega) (by omega) (by omega) L)

theorem criterion (B : ℕ → ℕ) (t : Tendsto B atTop atTop) :
    (∀ x, 0<x → Converges x) ↔ ∃ C : ℝ, ∃ᶠ T in atTop, ∃ L, outside T L (B T)≤C := by
  constructor
  · intro a
    refine ⟨0,Eventually.frequently (Eventually.of_forall fun T => ?_)⟩
    obtain ⟨L,g⟩ := (extinct a T).exists
    refine ⟨L,le_trans ?_ g.le⟩
    unfold outside GuardArmStrip.total mass
    apply Finset.sum_le_sum
    intro h _
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Nat.cast_le.mpr
    unfold tally;apply HubVariance.mono
    intro x _
    by_cases e : 2^h≤x ∧ Strip T L x
    · simp [bit,e];split <;> omega
    · simp [bit,e]
  · rintro ⟨C,g⟩ x p
    by_contra e
    obtain ⟨U,q⟩ := escape ⟨x,p,e⟩ C
    apply g
    filter_upwards [q,t.eventually (eventually_ge_atTop U)] with T a b
    rintro ⟨L,h⟩;exact (a _ b L).not_ge h
#print axioms ceiling
#print axioms escape
#print axioms criterion
end
end ExitRecord
