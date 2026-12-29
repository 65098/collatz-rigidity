-- Lean 4.30.0-rc2. Weighted extension of StripFanCore with partially removed fibres.
import IslandPortWeightBands
namespace IslandPortWeightCore
open StripMeetFan StripPostClock IslandPortMenuFee GuardSourceTower CrossScale Clock24 Classical
noncomputable section
variable (S : Pool)
def P (W : ℕ) := 2^(4*unit W)
def L (W : ℕ) := limit W/2
def freq (T : Pool) (B W r x : ℕ) :=
  ((T (B+W-1)).filter fun y => y%2^B=r ∧ run y (B+W+W)=x).card
def sumAt (T : Pool) (B W r z : ℕ) (p : Key) :=
  ∑ x∈fan S B W r z p, freq T B W r x
def active (B W r z : ℕ) (p : Key) := sumAt S S B W r z p < 2^L W
def heavy (T : Pool) (B W r z : ℕ) (p : Key) :=
  (fan S B W r z p).filter fun x => active S B W r z p ∧
    sumAt S T B W r z p < P W*freq T B W r x
def now (T : Pool) (_j _w _d c : ℕ) : StripAnchor.Table :=
  fun B W r => (keys W).biUnion (heavy S T B W r (r%2^c))
def remove (T : Pool) := IslandPortMenuPool.loss StripPostClock.C (now S T)
def step : ℕ → Pool
  | 0 => S
  | n+1 => fun j => step n j \ remove S (step n) j

def core (j : ℕ) := (S j).filter fun y => ∀ n, y∈step S n j

theorem down {a b : ℕ} (h : a≤b) (j : ℕ) : step S b j ⊆ step S a j := by
  induction b, h using Nat.le_induction with
  | base => exact Finset.Subset.refl _
  | succ n _ ih => exact fun _ u => ih (Finset.mem_sdiff.mp u).1

theorem sub (j : ℕ) : core S j ⊆ S j := Finset.filter_subset _ _

theorem stable (j : ℕ) : ∃ n, step S n j = core S j := by
  let P := fun c => ∃ n, (step S n j).card = c
  have f : ∃ c, P c := ⟨_,0,rfl⟩
  obtain ⟨n,hn⟩ := Nat.find_spec f
  have b : ∀ m, (step S n j).card ≤ (step S m j).card := by
    intro m
    rw [hn]
    exact Nat.find_min' f ⟨m,rfl⟩
  refine ⟨n,Finset.Subset.antisymm (fun y v => Finset.mem_filter.mpr
    ⟨down S (Nat.zero_le n) j v,fun m => ?_⟩) (fun y v => (Finset.mem_filter.mp v).2 n)⟩
  have e := Finset.eq_of_subset_of_card_le (down S (le_max_left n m) j) (b (max n m))
  exact down S (le_max_right n m) j (e.symm ▸ v)

variable (B W r z : ℕ) (p : Key)
def first := IslandPortWeightBands.book (fan S B W r z p)
  (fun n => freq (step S n) B W r) (P W) (L W)
theorem cap : (first S B W r z p).card ≤ radius W := by
  apply (IslandPortWeightBands.size ..).trans
  rw [← mul_assoc]
  apply (Nat.mul_le_mul_right (P W) (Nat.div_mul_le_self (limit W) 2)).trans
  unfold P radius limit
  rw [← pow_add,show unit W+4*unit W=5*unit W by omega]
theorem covers (n : ℕ) :
    heavy S (step S n) B W r z p ⊆ first S B W r z p := by
  intro x h
  obtain ⟨u,l,a⟩ := Finset.mem_filter.mp h
  refine IslandPortWeightBands.covers (fan S B W r z p) (fun n => freq (step S n) B W r) (n:=n) (L:=L W) ?_ l u a
  intro i j t v _
  apply Finset.card_le_card
  intro y m
  obtain ⟨q,e⟩ := Finset.mem_filter.mp m
  exact Finset.mem_filter.mpr ⟨down S t _ q,e⟩
def allAt := (keys W).biUnion (first S B W r z)
def book (_j _w _d c : ℕ) : StripAnchor.Table := fun b w a => allAt S b w a (a%2^c)
def cost := IslandPortMenuPool.loss StripPostClock.C (book S)

theorem fits : FitsBook StripPostClock.C (book S) := by
  intro j w d
  refine ⟨(Finset.card_range _).le,fun _ _ b l u => ?_⟩
  unfold book allAt
  apply Finset.card_biUnion_le.trans
  apply (Finset.sum_le_card_nsmul _ _ (radius l) (fun p _ => cap _ _ _ _ _ _)).trans
  rw [smul_eq_mul,keys,Finset.card_product,Finset.card_product,Finset.card_range]
  unfold limit radius StripPostClock.unit
  rw [← pow_add,← pow_add,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem paid : Summable (mass (cost S)) := IslandPortMenuPool.paid _ _ (fits S)

theorem charge (n j : ℕ) : remove S (step S n) j ⊆ cost S j := by
  intro y v
  obtain ⟨q,h,m⟩ := Finset.mem_biUnion.mp v
  obtain ⟨f,c,a,U,s,e,t,l,u⟩ := Finset.mem_filter.mp m
  refine Finset.mem_biUnion.mpr ⟨q,h,Finset.mem_filter.mpr ⟨f,c,a,U,s,e,t,l,fun i g => ?_⟩⟩
  obtain ⟨k,b,r0⟩ := Finset.mem_biUnion.mp (u i g)
  exact Finset.mem_biUnion.mpr ⟨k,b,covers _ _ _ _ _ _ _ r0⟩

theorem retain (j : ℕ) : S j \ cost S j ⊆ core S j := by
  intro y v
  obtain ⟨f,g⟩ := Finset.mem_sdiff.mp v
  refine Finset.mem_filter.mpr ⟨f,?_⟩
  intro n
  induction n with
  | zero => exact f
  | succ n ih => exact Finset.mem_sdiff.mpr ⟨ih,fun p => g (charge S n j p)⟩

theorem survives (v : ¬Summable (mass S)) : ¬Summable (mass (core S)) := by
  intro e
  apply ForestRich.remove v (paid S)
  exact Summable.of_nonneg_of_le (fun i => by unfold mass;positivity)
    (fun j => div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card (retain S j)))
      (by positivity)) e
theorem excluded {T : Pool} {j W y k u : ℕ} (fy : y<2^(j+1)) (v : y∉remove S T j)
    (w : 96≤W) (b : j≤W^8) (s : k+W≤u) (a : u≤j) (z : k+1<2^(bits W)) :
    run (y%2^(u+1)) (u+1+W) ∉ (keys W).biUnion (heavy S T (u+1-W) W (y%2^(u+1-W)) (y%2^(k+1))) := by
  let V : Finset ℕ := {u+1}
  have p : ∀ i∈V, W≤ i ∧ i≤j+1 := by
    intro i h;have r : i=u+1 := Finset.mem_singleton.mp h;omega
  have q : IslandPortMultiAnchor.sep W V := by
    intro i h r o
    have : i=u+1 := Finset.mem_singleton.mp h
    have : r=u+1 := Finset.mem_singleton.mp o
    omega
  have h : k+1∈StripPostClock.C j W V.card := by
    simpa [StripPostClock.C,IslandPortAncestorDelay.C,V] using z
  obtain ⟨i,r,no⟩ := IslandPortMenuPool.fails fy v w b (Finset.singleton_nonempty _) p q h
  have g : i=u+1 := Finset.mem_singleton.mp r
  subst i
  unfold IslandPortMultiAnchor.hit now at no
  rwa [Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by omega : k+1≤u+1-W))] at no


theorem inside {j y k u : ℕ} {q : Key} (f : y<2^(j+1)) (v : y∈core S j)
    (w : 96≤W) (b : j≤W^8) (s : k+W≤u) (a : u≤j) (z : k+1<2^(bits W))
    (e : q∈keys W) :
    let B := u+1-W
    let r := y%2^B
    let x := run (y%2^(u+1)) (u+1+W)
    let t := y%2^(k+1)
    active S B W r t q → x∈fan S B W r t q →
    P W*freq (core S) B W r x ≤ sumAt S (core S) B W r t q := by
  intro B r x t act mem
  obtain ⟨n,en⟩ := stable S u
  have no := excluded S f (Finset.mem_sdiff.mp ((Finset.mem_filter.mp v).2 (n+1))).2 w b s a z
  have ne : P W*freq (step S n) B W r x ≤ sumAt S (step S n) B W r t q :=
    le_of_not_gt fun h => no (Finset.mem_biUnion.mpr ⟨q,e,Finset.mem_filter.mpr ⟨mem,act,h⟩⟩)
  unfold sumAt freq at ne ⊢
  rw [show B+W-1=u by unfold B;omega,en] at ne
  rw [show B+W-1=u by unfold B;omega]
  exact ne
#print axioms inside
#print axioms survives
#print axioms excluded
end
end IslandPortWeightCore
