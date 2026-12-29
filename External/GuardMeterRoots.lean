-- Lean 4.30.0-rc2. Arbitrarily chosen forward paths for every endpoint.
import GuardLinkTailReturn
import GuardArmMeter
import GuardClockRestartFinal
namespace GuardMeterRoots
open CrossScale Clock24 Finset Classical PrimitiveRoots WordCover
noncomputable section

theorem tallyEq (P : ℕ → Prop) (N : ℕ) :
    tally P N=((range N).filter P).card := by
  induction N with
  | zero => rfl
  | succ n ih =>
    unfold tally at *
    rw [OddCharge.bill,ih,range_add_one,filter_insert]
    by_cases e : P n <;> simp [bit,e]

def Hit (d : ℕ) (A : ℕ → Finset ℕ) (x : ℕ) :=
  ∃ z∈A (run x d), ∃ j,run z j=x

theorem cover (N d Y b K : ℕ) (A : ℕ → Finset ℕ) (P : ℕ → Prop)
    (budget : ∀ y<Y,(A y).card≤K)
    (h : ∀ x<N,P x → run (x+b) d<Y ∧ Hit d A (x+b)) :
    tally P N≤Y*(K*(d+1)) := by
  let S := (range N).filter P
  let F := fun y => S.filter fun x => run (x+b) d=y
  let W := fun y z => (F y).filter fun x => ∃ j,run z j=x+b
  have w (y z : ℕ) : (W y z).card≤d+1 := by
    apply GuardLinkTailReturn.visits (F y) z d (fun x => x+b)
    · intro i _ j _ e
      exact Nat.add_right_cancel e
    exact fun i I j J => (mem_filter.mp I).2.trans (mem_filter.mp J).2.symm
  have f (y : ℕ) (e : y∈range Y) : ((A y).biUnion (W y)).card≤K*(d+1) := by
    apply card_biUnion_le.trans
    apply (sum_le_sum (fun z _ => w y z)).trans
    simpa using Nat.mul_le_mul_right (d+1) (budget y (mem_range.mp e))
  have sub : S⊆(range Y).biUnion (fun y => (A y).biUnion (W y)) := by
    intro x X
    obtain ⟨m,p⟩ := mem_filter.mp X
    obtain ⟨l,z,Z,j,r⟩ := h x (mem_range.mp m) p
    exact mem_biUnion.mpr ⟨_,mem_range.mpr l,mem_biUnion.mpr
      ⟨z,Z,mem_filter.mpr ⟨mem_filter.mpr ⟨X,rfl⟩,j,r⟩⟩⟩
  rw [tallyEq]
  apply (card_le_card sub).trans
  apply card_biUnion_le.trans
  exact (sum_le_sum f).trans (by simp)

def depth (h : ℕ) := 14*(h/8)
def width (h : ℕ) := 2^(h-5*(h/8)/2)
def slots (h : ℕ) := 2^(2*(h/8))

theorem contract {h x : ℕ} (big : 4096≤h) (m : x≤2*2^h)
    (p : IslandRestartClock.Track (h/8) x) : run x (depth h)<width h := by
  let k := h/8
  have b : 16≤k := by unfold k;omega
  have t : GuardClockTrack.Track k x := by
    intro i I
    have := p i (by unfold k at *;omega)
    unfold k at *;omega
  have e := GuardClockTrack.estimate b le_rfl t (b:=x) (by omega)
    (y:=run x (14*k)) (Nat.le_add_right _ _)
  have f : GuardClockTrack.width k≤2^h := by
    unfold GuardClockTrack.width
    exact Nat.pow_le_pow_right (by decide) (by unfold k;omega)
  have g : x+GuardClockTrack.width k<2^(h+2) := by
    rw [pow_add];have := Nat.two_pow_pos h;omega
  have a : 3^odds x (14*k)≤2^(14*k-5*k/2-2) := by
    apply le_of_pow_le_pow_left₀ (by decide : 5≠0) (by positivity)
    rw [←pow_mul,←pow_mul,mul_comm (odds x (14*k)),pow_mul 3]
    apply (Nat.pow_le_pow_left (by decide : 3^5≤(2:ℕ)^8) _).trans
    rw [←pow_mul]
    have := t (14*k) le_rfl
    exact Nat.pow_le_pow_right (by decide) (by unfold k at *;omega)
  apply Nat.lt_of_mul_lt_mul_left (a:=2^(14*k))
  change 2^(14*k)*run x (14*k)<2^(14*k)*2^(h-5*k/2)
  apply e.trans_lt
  apply (Nat.mul_lt_mul_of_pos_left g (by positivity : 0<3^odds x (14*k))).trans_le
  apply (Nat.mul_le_mul_right _ a).trans
  rw [←pow_add,←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by unfold k;omega)
#print axioms cover
#print axioms contract
end
end GuardMeterRoots
