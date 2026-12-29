-- Lean 4.30.0-rc2. One rank parity removes rounding losses in all coordinates.
import GuardDualSlope
import ForestCoreGrid
namespace GuardDualHalf
open GuardDualTable GuardDualSync GuardDualStrip GuardDualOrder GuardDualSlope ForestGateFamily
open ForestDualGate GateTest ForestCoreMatrix Finset Classical Filter
noncomputable section
variable {n : ℕ} {S : Finset ℕ} {D : ℕ → Data n}
def rank (S : Finset ℕ) (D : ℕ → Data n) (i : ℕ) :=
  (S.filter (fun k => low (D k)<low (D i))).card
theorem parity (S : Finset ℕ) (D : ℕ → Data n) :
    ∃ U⊆S, S.card≤U.card*2 ∧ ∀ i∈U,∀ k∈U,rank S D i%2=rank S D k%2 := by
  let F := fun a => S.filter fun i => rank S D i%2=a
  obtain ⟨a,_,h⟩ := exists_max_image (range 2) (fun a => (F a).card)
    ⟨0,mem_range.mpr (by decide)⟩
  refine ⟨F a,filter_subset ..,?_,fun i v k w =>
    (mem_filter.mp v).2.trans (mem_filter.mp w).2.symm⟩
  have g : S⊆(range 2).biUnion F := fun i v => mem_biUnion.mpr
    ⟨_,mem_range.mpr (Nat.mod_lt _ (by decide)),mem_filter.mpr ⟨v,rfl⟩⟩
  have u := (card_le_card g).trans (card_biUnion_le.trans (sum_le_card_nsmul _ _ _ h))
  rwa [card_range,smul_eq_mul,mul_comm] at u
theorem between (g : Grid S D) {i k} (u : i∈S) (l : low (D i)<low (D k))
    (e : rank S D i%2=rank S D k%2) :
    ∃ y∈S,low (D i)<low (D y) ∧ low (D y)<low (D k) := by
  by_contra! t
  have z : (S.filter fun a => low (D a)<low (D k)) =
      insert i (S.filter fun a => low (D a)<low (D i)) := by
    ext a
    simp only [mem_filter,mem_insert]
    constructor
    · rintro ⟨h,b⟩
      rcases lt_trichotomy (low (D a)) (low (D i)) with v|v|v
      · exact Or.inr ⟨h,v⟩
      · exact Or.inl (distinct g h u v)
      exact (b.not_ge (t a h v)).elim
    rintro (rfl|⟨h,b⟩)
    · exact ⟨u,l⟩
    exact ⟨h,b.trans l⟩
  unfold rank at e
  rw [z,card_insert_of_notMem (by simp)] at e
  omega
theorem separated (g : Grid S D) {i k} (u : i∈S) (v : k∈S) (l : low (D i)<low (D k))
    (e : rank S D i%2=rank S D k%2) (j : Fin (n+1)) (b : Bool) : 2≤sep (D i) (D k) j b := by
  obtain ⟨y,t,a,c⟩ := between g u l e
  have p := strict g u t (by rintro rfl;omega) a.le j
  have q := strict g t v (by rintro rfl;omega) c.le j
  cases b <;> simp only [sep,out,Bool.false_eq_true,↓reduceIte] <;> omega
def Shrink (F G : Data n) := ∀ j k : Fin (n+1), ∀ b c : Bool,
  2≤sep F G j b ∧ 2^G.h j*sep F G j b≤24*(2^G.h k*sep F G k c)
theorem shrink (a : 2^128≤n) (g : Grid S D) {i k} (u : i∈S) (v : k∈S)
    (l : low (D i)<low (D k)) (e : rank S D i%2=rank S D k%2) : Shrink (D i) (D k) := by
  intro j h b c
  have z := separated g u v l e j b
  have t := separated g u v l e h c
  refine ⟨z,?_⟩
  linarith only [(GuardDualSlope.scale a g u v l.le j b).1,
    (GuardDualSlope.scale a g u v l.le h c).2,Nat.mul_le_mul_left (2^(D k).h j) z,
    Nat.mul_le_mul_left (2^(D k).h h) t]
theorem across {F G : Data n} (s : Shrink F G) (j k : Fin (n+1)) (b c : Bool)
    (d : G.h k≤G.h j) : 2^(G.h j-G.h k)*sep F G j b≤24*sep F G k c := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos (G.h k))
  rw [← mul_assoc,← pow_add,Nat.add_sub_of_le d,mul_left_comm]
  simpa only [mul_left_comm, mul_comm, mul_assoc] using (s j k b c).2
theorem forced (bad : ∃ x,0<x ∧ ¬Converges x) :
    ∃ᶠ n in atTop, ∃ (S : Finset ℕ) (D : ℕ → Data n), Grid S D ∧ (∀ i∈S, Deep (D i)) ∧
      (∀ i∈S,∀ k∈S,low (D i)<low (D k) → Shrink (D i) (D k)) ∧
      2^bits n < (S.card+1)*2^(extraFee n+fee n+1) := by
  apply ((ForestCoreGrid.forced bad).and_eventually (eventually_ge_atTop (2^128))).mono
  rintro n ⟨⟨S,D,g,d,r⟩,a⟩
  obtain ⟨U,t,z,b⟩ := parity S D
  refine ⟨U,D,⟨⟨fun i v => g.1.1 _ (t v),fun i v k w => g.1.2.1 _ (t v) _ (t w),
    fun i v k w => g.1.2.2 _ (t v) _ (t w)⟩,fun i v k w => g.2 _ (t v) _ (t w)⟩,
    fun i v => d _ (t v),fun i v k w l => shrink a g (t v) (t w) l (b i v k w),r.trans_le ?_⟩
  rw [pow_succ',← mul_assoc]
  exact Nat.mul_le_mul_right _ (by omega)
#print axioms forced
#print axioms across
end
end GuardDualHalf
