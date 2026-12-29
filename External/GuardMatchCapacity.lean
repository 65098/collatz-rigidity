-- Lean 4.30.0-rc2. Labeled half scale and all smaller scales simultaneously.
import GuardMatchPower
namespace GuardMatchCapacity
open GuardMatchPower GuardClockBands GuardClockMeshCut GuardClockReuse GuardClockSix
open ScaleMatching ScaleFloor GateTest StripMesh Filter IslandPortUnique Classical
noncomputable section
def Rich (h n : ℕ) (A p : ℝ) :=
  ∃ M : Finset (ℕ × ℕ), Matching h n M ∧ A/((h:ℝ)+1)^p < relative n M.card ∧
    (StripClock.span h≤n/7 → ∀ e∈M, ∃! q : ℤ × ℤ, Label n e.1 e.2 q.1 q.2)

theorem tagged {h n y z : ℕ} (f : Fits h n) (s : StripClock.span h≤n/7)
    (g : GuardClockThin.ThinEdge h n y z) :
    ∃! q : ℤ × ℤ, Label n y z q.1 q.2 := by
  obtain ⟨x,_,a,⟨i,u,e⟩,⟨j,v,t⟩,_⟩ := g
  have l := IslandPortUnique.witness f s a.1.1.1
    (fun w => a.2 (.inl w)) (fun w => a.2 (.inr w)) u v e t
  exact ⟨(_, _),l,fun q b => Prod.ext (IslandPortUnique.unique b l).1 (IslandPortUnique.unique b l).2⟩

theorem rich {h n : ℕ} {A p : ℝ} (f : Fits h n) (v : n≤h/2)
    (a : ∃ M : Finset (ℕ × ℕ), Matching h n M ∧ fee A p h<charge h n M.card) :
    Rich h n A p := by
  obtain ⟨M,r,l⟩ := a
  refine ⟨M,r,?_,fun s e b => tagged f s (r.1 e b)⟩
  by_contra! z
  exact l.not_ge ((GuardMatchPower.compare f.1 v M.card).trans
    (mul_le_mul_of_nonneg_left z (by positivity)))

theorem forced (bad : ∃ x, 0<x ∧ ¬Converges x) :
    ∃ δ : ℝ, 0<δ ∧ ∀ A p : ℝ, 0≤A → 1<p →
    ∃ K : ℕ, ∀ k≥K, Good k → ∃ S : Finset ℕ, S⊆zone k ∧
      δ≤costOf S ∧ δ*k.sqrt≤S.card ∧
      (∀ h∈S, Fits h (h/2) ∧ StripClock.span h≤(h/2)/7 ∧
        ∀ n≤h/2, Fits h n → Rich h n A p) ∧
      ∀ h∈S, ∀ j∈S, ∀ y, Used h y → Used j y → h=j := by
  obtain ⟨δ,p,w⟩ := ScaleFloor.forced bad
  obtain ⟨H,f⟩ := eventually_atTop.mp halfReady
  refine ⟨δ/6,by positivity,fun A t u s => ?_⟩
  obtain ⟨K,g⟩ := w (GuardMatchPower.fee A t) (fun i => by unfold GuardMatchPower.fee;positivity) (paid u s)
  refine ⟨K+H+1,fun k l e => ?_⟩
  obtain ⟨S,v,z,_,a⟩ := g k (by omega) e
  obtain ⟨r,_,b⟩ := GuardClockSix.select S
  let D := lane S r
  have sub : D⊆S := Finset.filter_subset _ _
  have m : δ/6≤costOf D := by unfold D;linarith
  have fit (i : ℕ) (j : i∈D) : Fits i (i/2) ∧ StripClock.span i≤(i/2)/7 := by
    have := (Finset.mem_Ico.mp (v (sub j))).1
    exact f i (by omega)
  refine ⟨D,sub.trans v,m,?_,fun i j => ⟨(fit i j).1,(fit i j).2,
    fun n d q => rich q d ((a i (sub j)).2 n q)⟩,?_⟩
  · apply (mul_le_mul_of_nonneg_right m (Nat.cast_nonneg _)).trans
    unfold costOf
    rw [Finset.sum_mul]
    apply le_trans _ (by simp : (∑ _i ∈ D, (1:ℝ)) ≤ _)
    apply Finset.sum_le_sum
    intro i h
    have y := (Finset.mem_Ico.mp (v (sub h))).1
    have j := Nat.sqrt_le_sqrt (by omega : k≤ i-1)
    have o : 1≤k.sqrt := Nat.sqrt_le_sqrt (by omega : 1≤k)
    have d : (0:ℝ)<(i-1).sqrt := by exact_mod_cast (by omega : 0<(i-1).sqrt)
    unfold price
    rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ d,one_mul]
    exact_mod_cast j
  intro h i j o y x z
  exact GuardClockSix.unique (fit h i).1 (fit j o).1
    ((Finset.mem_filter.mp i).2.trans (Finset.mem_filter.mp o).2.symm) (touches x) (touches z)

theorem enough {A p : ℝ} (a : 0≤A) (v : 1<p)
    (cap : ∀ᶠ h in atTop, ∃ n≤h/2, Fits h n ∧ ¬Rich h n A p) :
    ∀ x, 0<x → Converges x := by
  intro x u
  by_contra b
  obtain ⟨δ,d,w⟩ := forced ⟨x,u,b⟩
  obtain ⟨K,g⟩ := w A p a v
  obtain ⟨H,f⟩ := eventually_atTop.mp cap
  obtain ⟨k,l,e⟩ := frequently_atTop.mp often (K+H)
  obtain ⟨S,s,m,_,t,_⟩ := g k (by omega) e
  have j : S.Nonempty := by
    by_contra! z
    simp [z,costOf] at m;linarith
  obtain ⟨h,r⟩ := j
  have := (Finset.mem_Ico.mp (s r)).1
  obtain ⟨n,p,z,c⟩ := f h (by omega)
  exact c ((t h r).2.2 n p z)

theorem halfSuffices {A p : ℝ} (a : 0≤A) (v : 1<p)
    (cap : ∀ᶠ h in atTop, ∀ M : Finset (ℕ × ℕ), Matching h (h/2) M →
      (∀ e∈M, ∃! q : ℤ × ℤ, Label (h/2) e.1 e.2 q.1 q.2) →
      relative (h/2) M.card≤A/((h:ℝ)+1)^p) :
    ∀ x, 0<x → Converges x := by
  apply enough a v
  filter_upwards [cap,halfReady] with h y z
  refine ⟨h/2,le_rfl,z.1,?_⟩
  rintro ⟨M,m,l,r⟩
  exact l.not_ge (y M m (r z.2))
#print axioms forced
#print axioms enough
#print axioms halfSuffices
end
end GuardMatchCapacity
