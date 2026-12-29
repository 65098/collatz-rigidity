-- Lean 4.30.0-rc2. Unconditional ordinary convergence comparison using FloorRootDensity.shell.
import IslandPortGateOrdinary
namespace IslandPortGateControl
open ForestGateFamily ForestGateUniversal IslandPortGateNormal IslandPortGateLists
open IslandPortGateDest IslandPortPostFork IslandPortGateOrdinary IslandPortDigitAfter
open GateTest Filter Finset Classical
noncomputable section

theorem shell : ∃ c J : ℕ, ∀ n≥J,
    2^height n ≤ 2*c*((ordinary n).card+(irregular n).card+1) := by
  obtain ⟨c,K,h⟩ := FloorRootDensity.shell 1 (by decide) (by decide)
  refine ⟨c,20+10*(K+1),fun n a => ?_⟩
  let N := 2^(height n-1)
  have p : K+1≤height n := by
    have := Nat.le_self_pow (by decide : 6≠0) (n+1)
    unfold height;omega
  have e : 2^height n=2*N := by
    unfold N
    rw [← pow_succ',Nat.sub_add_cancel (by omega : 1≤height n)]
  let A := (range N).filter (fun i => Converges (N+i))
  have k : N≤c*A.card := by
    have b : N≤c*PrimitiveRoots.tally (fun i => Converges (N+i)) N :=
      h N (by unfold N;exact (show K≤height n-1 by omega).trans Nat.lt_two_pow_self.le)
    have r : PrimitiveRoots.tally (fun i => Converges (N+i)) N=A.card :=
      by exact_mod_cast StripLaw.count (fun i => Converges (N+i)) N
    rwa [r] at b
  have r : A.card ≤ (insert N (band n)).card := by
    apply card_le_card_of_injOn (fun i => N+i)
    · intro i m
      obtain ⟨u,v⟩ := mem_filter.mp m
      have := mem_range.mp u
      by_cases l : i=0
      · simp [l]
      change N+i∈insert N (band n)
      exact mem_insert_of_mem (mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,v⟩)
    exact fun _ _ _ _ eq => Nat.add_left_cancel eq
  have g : band n ⊆ ordinary n ∪ irregular n := by
    intro x m
    by_cases b : x∈irregular n
    · exact mem_union_right _ b
    exact mem_union_left _ (mem_sdiff.mpr ⟨m,b⟩)
  have l := r.trans ((card_insert_le ..).trans
    (Nat.add_le_add_right ((card_le_card g).trans (card_union_le ..)) 1))
  rw [e,mul_assoc]
  exact Nat.mul_le_mul_left _ (k.trans (Nat.mul_le_mul_left _ l))

theorem cost {n j : ℕ} (a : 2^128≤n) (u : InBlock j n) :
    2^(clock j+3)*(many n*(n+1)*bill n)≤2^height n := by
  obtain ⟨_,_,_,f,_,c,l⟩ := scale a u
  have b : extra n+1≤2^clock j :=
    (show extra n+1≤j+1 by have := u.1;unfold extra;omega).trans c
  have z : feeAt n ≤ 2^(3+clock j+(height n-lower n)) := by
    have p : 1≤L n := Nat.two_pow_pos _
    have q := Nat.mul_le_mul_right (L n) b
    rw [pow_add,pow_add,show (2:ℕ)^3=8 by decide,mul_assoc]
    change 2*(2*(extra n*L n)+1) ≤ 8*(2^clock j*L n)
    rw [Nat.succ_mul] at q
    omega
  unfold bill
  apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ (l.trans c))
    (Nat.mul_le_mul (Nat.mul_le_mul b (Nat.mul_le_mul b b)) z))).trans
  unfold many
  simp only [← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have := shape (show 20≤n by omega)
  unfold lower;omega
theorem noise {n j : ℕ} (a : 2^128≤n) (u : InBlock j n) :
    2^(clock j+3)*(irregular n).card ≤ 2^height n := by
  have h := firstCost a u
  have l : 128≤j := by have := u.1;have := Nat.le_self_pow (by decide : 6≠0) (n+1);omega
  have e : 2^(clock j+3)≤(j+1)^4 := by
    have r := Nat.log2_self_le (show 7*j≠0 by omega)
    unfold clock
    rw [pow_add,pow_succ]
    exact (show 2^((7*j).log2)*2*2^3≤(j+1)^2 by nlinarith).trans
      (Nat.pow_le_pow_right (by omega) (by decide))
  exact (Nat.mul_le_mul_right _ e).trans (h.trans
    (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)))
theorem comparison : ∀ᶠ n in atTop, ∃ S ⊆ ordinary n, S.card=many n*(n+1) ∧
    ∀ x∈S, ∀ y∈S, x≠y → Disjoint (trace (extra n+1) x) (trace (extra n+1) y) := by
  obtain ⟨c,J,h⟩ := shell
  filter_upwards [eventually_ge_atTop J,eventually_ge_atTop c,eventually_ge_atTop (2^128)] with n v l a
  let j := (n+1)^6+1
  have u : InBlock j n := ⟨le_rfl,Nat.pow_lt_pow_left (show n+1<n+2 by omega) (by decide)⟩
  have z := cost a u
  have w := noise a u
  obtain ⟨_,_,_,f,_,b,t⟩ := scale a u
  have e : c≤2^clock j := (show c≤j+1 by omega).trans b
  have y := (h n v).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 e))
  have r : 2^(clock j+3)≤2^height n := Nat.pow_le_pow_right (by decide)
    (by have := shape (show 20≤n by omega);omega)
  apply chooseMany (by omega : 20≤n)
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos (clock j+3))
  rw [pow_add] at z w r ⊢
  have g := Nat.two_pow_pos (height n)
  nlinarith only [z,w,r,y,g]
#print axioms comparison
#print axioms shell
#print axioms cost
#print axioms noise
end
end IslandPortGateControl
