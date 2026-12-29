-- Lean 4.30.0-rc2. Additive cubes of true prefix offsets with a fixed common top word.
import GuardMassDigit
namespace GuardMassCube
open GuardMassReduce GuardMassDigit GuardMissEnergy GuardBloomCost Finset Classical
noncomputable section
inductive Cube (W : ℕ) : ℕ → Finset ℕ → Prop where
  | start : Cube W 0 {0}
  | step {n d T} : Cube W n T → T.sup id + W < d →
      Cube W (n+1) (T ∪ T.image (fun i => d+i))
theorem structureOf {W n T} (c : Cube W n T) :
    0∈T ∧ T.card=2^n ∧ ∀ i∈T, ∀ j∈T, i<j → i+W<j := by
  induction c with
  | start => simp
  | @step n d T h e ih =>
    have l (i) (m : i∈T) : i+W<d :=
      lt_of_le_of_lt (Nat.add_le_add_right (le_sup (f:=id) m) W) e
    have a : Disjoint T (T.image (fun i => d+i)) := by
      apply disjoint_left.mpr
      intro i m v
      obtain ⟨t,_,rfl⟩ := mem_image.mp v
      have := l _ m;omega
    refine ⟨mem_union_left _ ih.1,?_,?_⟩
    · rw [card_union_of_disjoint a,card_image_of_injective _ (fun i j r => Nat.add_left_cancel r),
        ih.2.1,pow_succ,mul_two]
    intro i p j q r
    rcases mem_union.mp p with u|u
    · rcases mem_union.mp q with v|v
      · exact ih.2.2 i u j v r
      obtain ⟨t,_,rfl⟩ := mem_image.mp v
      have := l _ u;omega
    obtain ⟨t,m,rfl⟩ := mem_image.mp u
    rcases mem_union.mp q with v|v
    · have := l _ v;omega
    obtain ⟨k,b,rfl⟩ := mem_image.mp v
    have := ih.2.2 t m k b (by omega)
    omega

variable (P : Family)
def pattern (T : Finset ℕ) (j : ℕ) := (P j).filter (fun y =>
  ∀ i∈T, i≤j ∧ y%2^(j-i+1)∈P (j-i))
theorem build (s : ∀ j,P j ⊆ DepthPool.pool j) (p : ¬Small P) (W n : ℕ) :
    ∃ T, Cube W n T ∧ ¬Small (pattern P T) := by
  induction n with
  | zero =>
    refine ⟨{0},.start,fun h => p (mono ?_ h)⟩
    intro j y m
    apply mem_filter.mpr
    refine ⟨m,fun i e => ?_⟩
    rw [mem_singleton.mp e,Nat.sub_zero,Nat.mod_eq_of_lt (mem_range.mp (fitsPool j (s j m)))]
    exact ⟨Nat.zero_le _,m⟩
  | succ n ih =>
    obtain ⟨T,c,h⟩ := ih
    have t : ∀ j,pattern P T j ⊆ DepthPool.pool j := fun j => (filter_subset _ _).trans (s j)
    obtain ⟨d,l,b⟩ := lag _ t h (T.sup id+W)
    refine ⟨_,.step c l,fun a => b (mono ?_ a)⟩
    intro j y m
    obtain ⟨u,g,r⟩ := mem_filter.mp m
    obtain ⟨v,e⟩ := mem_filter.mp u
    refine mem_filter.mpr ⟨v,fun i z => ?_⟩
    rcases mem_union.mp z with w|w
    · exact e _ w
    obtain ⟨k,f,rfl⟩ := mem_image.mp w
    obtain ⟨a,t⟩ := (mem_filter.mp r).2 k f
    rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega : j-d-k+1≤j-d+1))] at t
    rw [← Nat.sub_sub]
    exact ⟨by omega,t⟩
theorem forced (s : ∀ j,P j ⊆ DepthPool.pool j) (p : ¬Small P) (W n : ℕ) :
    ∃ T, Cube W n T ∧ T.card=2^n ∧ ∃ b<2^(T.sup id),
      ¬Small (word (pattern P T) (T.sup id) b) := by
  obtain ⟨T,c,h⟩ := build P s p W n
  refine ⟨T,c,(structureOf c).2.1,digit _ (fun j => (filter_subset _ _).trans (s j)) h ?_⟩
  intro j y m
  exact Finset.sup_le fun i z => ((mem_filter.mp m).2 i z).1
#print axioms structureOf
#print axioms forced
end
end GuardMassCube
