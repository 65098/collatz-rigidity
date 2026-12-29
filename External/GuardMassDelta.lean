-- Lean 4.30.0-rc2. A finite difference-set obstruction to failure of o(q).
import GuardMassFrequency
namespace GuardMassDelta
open GuardMassLocal GuardMassFrequency GuardMassReduce GuardMissEnergy GuardBloomCost
open GuardSourceTower Finset Classical
noncomputable section
variable (P : Family)
def lifted (d j : ℕ) := (range (2^(j+1))).filter fun y => d≤j ∧ y%2^(j-d+1) ∈ P (j-d)
theorem size {j d : ℕ} (h : d≤j) : mass (lifted P d) j ≤ mass P (j-d) := by
  have u : (lifted P d j).card ≤ (P (j-d)).card * 2^d := by
    rw [← card_range (2^d),← card_product]
    apply card_le_card_of_injOn (fun y => (y%2^(j-d+1),y/2^(j-d+1)))
    · intro y v
      obtain ⟨p,_,q⟩ := mem_filter.mp v
      apply mem_product.mpr
      refine ⟨q,mem_range.mpr ?_⟩
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _),← pow_add,show d+(j-d+1)=j+1 by omega]
      exact mem_range.mp p
    intro y _ z _ e
    obtain ⟨a,b⟩ := Prod.mk.inj e
    have t := Nat.mod_add_div y (2^(j-d+1))
    rw [a,b,Nat.mod_add_div] at t
    exact t.symm
  unfold mass
  rw [div_le_div_iff₀ (by positivity) (by positivity),
    show (2:ℝ)^(j+1)=2^d*2^(j-d+1) by rw [← pow_add,show d+(j-d+1)=j+1 by omega],← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast u) (by positivity)
theorem liftSmall (d : ℕ) (s : Small P) : Small (lifted P d) := by
  intro ε e
  obtain ⟨B,b,l⟩ := s ε e
  refine ⟨B,b,fun q T t => ?_⟩
  let U := T.filter (d≤·)
  let f := fun j => j-d
  have i : Set.InjOn f (U : Set ℕ) := by
    intro x m y v h
    have := (mem_filter.mp m).2
    have := (mem_filter.mp v).2
    unfold f at h;omega
  have a := l q (U.image f) (card_image_le.trans ((card_filter_le ..).trans t))
  rw [sum_image i] at a
  apply le_trans _ a
  rw [← sum_subset (show U⊆T from filter_subset _ _) (by
    intro j p n
    have z : ¬d≤j := fun h => n (mem_filter.mpr ⟨p,h⟩)
    simp [mass,lifted,z])]
  exact sum_le_sum fun j m => size P (mem_filter.mp m).2

def bad (W : ℕ) := (range (W+1)).filter fun d => Small (pair P d)
def lost (W j : ℕ) := (range (W+1)).biUnion fun t =>
  (bad P W).biUnion fun d => lifted (pair P d) t j
theorem lostSmall (W : ℕ) : Small (lost P W) :=
  GuardMassReduce.union (fun t j => (bad P W).biUnion fun d => lifted (pair P d) t j)
    _ (fun t _ => GuardMassReduce.union (fun d => lifted (pair P d) t) _
      (fun _ h => liftSmall _ t (mem_filter.mp h).2))

theorem differences (p : ∀ j,P j ⊆ DepthPool.pool j) (b : ¬Small P) :
    ∃ m : ℕ, 0<m ∧ ∀ s : ℕ, 0<s → ∃ D ⊆ range ((m*s)^2), s^2≤D.card ∧
      ∀ a∈D, ∀ c∈D, a<c → ¬Small (pair P (c-a)) := by
  obtain ⟨m,u,h⟩ := dense P p b
  refine ⟨m,u,fun s l => ?_⟩
  let W := (m*s)^2
  have q : ¬∀ j,many P m s j ⊆ lost P W j := fun f => h s l (mono f (lostSmall P W))
  obtain ⟨j,v⟩ := not_forall.mp q
  obtain ⟨y,t,n⟩ := not_subset.mp v
  obtain ⟨e,k⟩ := mem_filter.mp t
  let U := past P W j y
  let f := fun i => j-1-i
  have r (i) (z : i∈U) : i<j ∧ j≤ i+W ∧ y%2^(i+1)∈P i :=
    ⟨mem_range.mp (mem_filter.mp (mem_filter.mp z).1).1,(mem_filter.mp z).2,(mem_filter.mp (mem_filter.mp z).1).2⟩
  have inj : Set.InjOn f (U : Set ℕ) := by
    intro i a d c g
    have := (r i a).1
    have := (r d c).1
    unfold f at g;omega
  refine ⟨U.image f,?_,by rw [card_image_of_injOn inj];exact k,?_⟩
  · intro i a
    obtain ⟨w,z,rfl⟩ := mem_image.mp a
    have := r w z
    apply mem_range.mpr
    change f w<W
    unfold f;omega
  intro a g c o l w
  obtain ⟨i,ii,rfl⟩ := mem_image.mp g
  obtain ⟨d,dd,rfl⟩ := mem_image.mp o
  obtain ⟨a1,a2,a3⟩ := r i ii
  obtain ⟨d1,d2,d3⟩ := r d dd
  unfold f at *
  rw [show j-1-d-(j-1-i)=i-d by omega] at w
  apply n
  refine mem_biUnion.mpr ⟨j-i,mem_range.mpr (by omega),mem_biUnion.mpr
    ⟨i-d,mem_filter.mpr ⟨mem_range.mpr (by omega),w⟩,mem_filter.mpr ⟨fitsPool _ (p _ e),by omega,?_⟩⟩⟩
  rw [show j-(j-i)=i by omega]
  refine mem_filter.mpr ⟨a3,by omega,?_⟩
  rw [show i-(i-d)=d by omega,Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega : d+1 ≤ i+1))]
  exact d3

theorem delta (p : ∀ j,P j ⊆ DepthPool.pool j) (b : ¬Small P) :
    ∃ N : ℕ, ∀ F : Finset ℕ, N<F.card → ∃ a∈F, ∃ c∈F, a<c ∧ ¬Small (pair P (c-a)) := by
  obtain ⟨m,_,h⟩ := differences P p b
  refine ⟨m^2,fun F l => ?_⟩
  let L := F.sup id
  let s := L+1
  obtain ⟨D,d,e,k⟩ := h s (Nat.succ_pos _)
  by_contra! n
  have j : F.card*D.card ≤ L+(m*s)^2 := by
    rw [← card_product]
    apply le_trans _ (card_range (L+(m*s)^2)).le
    apply card_le_card_of_injOn (fun z => z.1+z.2)
    · intro a t
      obtain ⟨u,v⟩ := mem_product.mp t
      exact mem_range.mpr (Nat.add_lt_add_of_le_of_lt (le_sup (f:=id) u) (mem_range.mp (d v)))
    rintro ⟨a,i⟩ u ⟨c,w⟩ v f
    obtain ⟨a1,i1⟩ := mem_product.mp u
    obtain ⟨c1,w1⟩ := mem_product.mp v
    change a+i=c+w at f
    rcases lt_trichotomy a c with r|r|r
    · have t := n a a1 c c1 r
      rw [show c-a=i-w by omega] at t
      exact (k w w1 i i1 (by omega) t).elim
    · exact Prod.ext r (show i=w by omega)
    have t := n c c1 a a1 r
    rw [show a-c=w-i by omega] at t
    exact (k i i1 w w1 (by omega) t).elim
  have v := (Nat.mul_le_mul l e).trans j
  rw [mul_pow,Nat.succ_mul] at v
  have x : L<s^2 := by unfold s;nlinarith
  omega

theorem sufficient (p : ∀ j,P j ⊆ DepthPool.pool j)
    (h : ∀ N : ℕ, ∃ F : Finset ℕ, N<F.card ∧
      ∀ a∈F, ∀ c∈F, a<c → Small (pair P (c-a))) : Small P := by
  by_contra b
  obtain ⟨N,u⟩ := delta P p b
  obtain ⟨F,l,g⟩ := h N
  obtain ⟨a,f,c,z,r,t⟩ := u F l
  exact t (g a f c z r)
#print axioms differences
#print axioms delta
#print axioms sufficient
end
end GuardMassDelta
