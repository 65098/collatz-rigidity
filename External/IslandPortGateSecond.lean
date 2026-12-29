-- Lean 4.30.0-rc2. High density ordinary starts with a second landing in bounded time.
import IslandPortGateLift
namespace IslandPortGateSecond
open ForestGateFamily ForestGateUniversal IslandPortGateNormal IslandPortGateLists
open IslandPortGateDest IslandPortGateOrdinary IslandPortDigitAfter IslandPortGateControl
open IslandLadderMass StripGateClock GateTest FloorVisits Filter Finset Classical CrossScale
noncomputable section
def depth (n : ℕ) := height n-1
def late (n : ℕ) := (range (2*2^depth n)).filter (exceptional (depth n))
def clean (n : ℕ) := (ordinary n \ late n).erase (2^height n)

theorem depthLarge : Tendsto depth atTop atTop := by
  apply tendsto_atTop.2
  intro k
  filter_upwards [eventually_ge_atTop (10*(k+1))] with n a
  have := Nat.le_self_pow (by decide : 6≠0) (n+1)
  unfold depth height;omega
theorem dense : ∃ C : ℕ, 0<C ∧ ∀ᶠ n in atTop, 2^height n≤C*(clean n).card := by
  obtain ⟨c,J,h⟩ := shell
  let K := c+1
  have p : 0<K := by unfold K;omega
  have sm := IslandLadderMass.paid.tendsto_atTop_zero.eventually
    (gt_mem_nhds (by positivity : (0:ℝ)<1/(16*K)))
  refine ⟨4*K,by omega,?_⟩
  filter_upwards [eventually_ge_atTop J,eventually_ge_atTop (2^128),
    eventually_ge_atTop (16*K),depthLarge.eventually sm] with n v a l g
  let j := (n+1)^6+1
  have u : InBlock j n := ⟨le_rfl,Nat.pow_lt_pow_left (show n+1<n+2 by omega) (by decide)⟩
  obtain ⟨_,_,_,f,_,b,t⟩ := scale a u
  have r : 16*K≤2^clock j := (show 16*K≤j+1 by omega).trans b
  have z : 16*K*(irregular n).card≤2^height n :=
    (Nat.mul_le_mul_right _ (r.trans (Nat.pow_le_pow_right (by decide) (by omega)))).trans (noise a u)
  have e : 2^height n=2*2^depth n := by
    have := shape (show 20≤n by omega)
    rw [depth,← pow_succ',Nat.sub_add_cancel (by omega : 1≤height n)]
  have m : 16*K*(late n).card≤2^height n := by
    change GuardRunStack.rate exceptional (depth n) < 1/(16*K:ℝ) at g
    rw [GuardRunStack.rate,StripLaw.count,div_lt_div_iff₀ (by positivity) (by positivity),one_mul,
      mul_comm] at g
    apply le_trans _ (Nat.pow_le_pow_right (by decide : 0<2) (Nat.sub_le (height n) 1))
    unfold late
    exact_mod_cast g.le
  have u0 : ordinary n ⊆ insert (2^height n) (clean n) ∪ late n := by
    intro x o
    by_cases q : x∈late n
    · exact mem_union_right _ q
    apply mem_union_left
    by_cases q0 : x=2^height n
    · exact mem_insert.mpr (.inl q0)
    exact mem_insert_of_mem (mem_erase.mpr ⟨q0,mem_sdiff.mpr ⟨o,q⟩⟩)
  have t0 := (card_le_card u0).trans ((card_union_le ..).trans
    (Nat.add_le_add_right (card_insert_le ..) _))
  have s := (h n v).trans (Nat.mul_le_mul (show 2*c≤2*K by unfold K;omega)
    (Nat.add_le_add_right (Nat.add_le_add_right t0 _) _))
  have y : 16*K≤2^height n := r.trans (Nat.pow_le_pow_right (by decide)
    (by have := shape (show 20≤n by omega);omega))
  nlinarith only [s,y,z,m]

theorem lands : ∀ᶠ n in atTop, ∀ x∈clean n,
    x∈ordinary n ∧ 2^depth n≤x ∧ x<2^height n ∧
    ∃ t≤6*height n, Landing (2^lower n) x (dest n x) t := by
  filter_upwards [depthLarge.eventually StripGateClock.large,eventually_ge_atTop 20] with n a p
  intro x m
  obtain ⟨e,g⟩ := mem_erase.mp m
  obtain ⟨u,v⟩ := mem_sdiff.mp g
  obtain ⟨l,_,r,c⟩ := ok u
  have b := shape p
  have w : depth n+1=height n := Nat.sub_add_cancel (by omega)
  have z := congrArg (fun i => (2:ℕ)^i) w
  change 2^(depth n+1)=2^height n at z
  rw [pow_succ'] at z
  have f : ¬exceptional (depth n) x := fun t => v (mem_filter.mpr ⟨mem_range.mpr (by omega),t⟩)
  obtain ⟨i,h,q⟩ := reaches a.1 a.2 (show depth n/20≤lower n by unfold lower;omega)
    (by rw [w];omega : x<2^(depth n+1)) f
  obtain ⟨t,o⟩ := land (n:=n) c
  have t0 : t ≤ i := le_of_not_gt fun t1 => (o.2.2 i t1).not_ge q
  exact ⟨u,by omega,by omega,t,by omega,o⟩
#print axioms lands
#print axioms dense
end
end IslandPortGateSecond
