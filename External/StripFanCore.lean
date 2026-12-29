-- Lean 4.30.0-rc2. Charge an arbitrary number of pruning rounds to ONE admissible menu.
import StripFanJoint
namespace StripFanCore
open StripMeetFan StripPostClock IslandPortMenuFee GuardSourceTower CrossScale Clock24 Classical
noncomputable section
variable (S : Pool)

def step : ℕ → Pool
  | 0 => S
  | n+1 => fun j => step n j \ removed (step n) j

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
def thin (n : ℕ) := (fan (step S n) B W r z p).card < radius W
def first := if h : ∃ n, thin S B W r z p n then fan (step S (Nat.find h)) B W r z p else ∅

theorem cap : (first S B W r z p).card ≤ radius W := by
  unfold first
  split
  next h => exact (show (fan (step S (Nat.find h)) B W r z p).card < radius W from Nat.find_spec h).le
  simp

theorem covers (n : ℕ) :
    small W (fan (step S n) B W r z p) ⊆ first S B W r z p := by
  intro x v
  unfold small at v
  split at v
  next l =>
    have a : ∃ i, thin S B W r z p i := ⟨n,l⟩
    rw [first,dif_pos a]
    obtain ⟨q,t⟩ := Finset.mem_filter.mp v
    obtain ⟨y,u,e⟩ := Finset.mem_image.mp q
    obtain ⟨h,g⟩ := Finset.mem_filter.mp u
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
      ⟨y,Finset.mem_filter.mpr ⟨down S (Nat.find_min' a l) _ h,g⟩,e⟩,t⟩
  simp at v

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

theorem charge (n j : ℕ) : removed (step S n) j ⊆ cost S j := by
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
theorem inside {j y k u d t : ℕ} (f : y<2^(j+1)) (v : y∈core S j)
    (w : 96≤W) (b : j≤W^8) (s : k+W≤u) (a : u≤j) (z : k+1<2^(bits W))
    (h : y%2^(u+1)∈core S u) (l : d<limit W) (q : t<limit W)
    (m : run (y%2^(u+1)) (u+1+W+d)=run (y%2^(k+1)) t) :
    let x := run (y%2^(u+1)) (u+1+W)
    let F := fan (core S) (u+1-W) W (y%2^(u+1-W)) (y%2^(k+1)) (d,t,odds x d)
    x∈F ∧ radius W≤F.card := by
  obtain ⟨n,e⟩ := stable S u
  have r := (Finset.mem_sdiff.mp ((Finset.mem_filter.mp v).2 (n+1))).2
  have g := forced f r w b s a z ((Finset.mem_filter.mp h).2 n) l q m
  dsimp only [fan,sources] at g ⊢
  rw [show u+1-W+W=u+1 by omega,Nat.add_sub_cancel] at g ⊢
  rwa [e] at g

#print axioms stable
#print axioms paid
#print axioms retain
#print axioms survives
#print axioms inside
end
end StripFanCore
