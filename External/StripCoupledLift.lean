-- Lean 4.30.0-rc2. Independent finite control on original adjacent sources.
import StripCoupledDelay
import StripCentralFiber
namespace StripCoupledLift
open Clock24 CrossScale GateTest FloorVisits Finset Classical StripPrice GuardClockTail
noncomputable section
variable {j x y u v a b t m n i : ℕ}

open StripCoupledWide StripCoupledGuard StripCoupledGroup StripCoupledDelay
variable {V S : Finset ℕ} {L R q K : ℕ}

theorem mod_pre (x K L : ℕ) : ∃ t<2^L, run (x+2^K*t) K%2^L=0 := by
  let F := fun i : Fin (2^L) =>
    (⟨run (x+2^K*i.val) K%2^L,Nat.mod_lt _ (Nat.two_pow_pos _)⟩ : Fin (2^L))
  have inj : Function.Injective F := by
    intro i k e
    have h : run (x+2^K*i.val) K%2^L=run (x+2^K*k.val) K%2^L := congrArg Fin.val e
    rw [(DeepFork.shadow ..).2,(DeepFork.shadow ..).2] at h
    have c : Nat.Coprime (2^L) (3^odds x K) :=
      ((by decide : Nat.Coprime 2 3).pow_left _).pow_right _
    have w : i.val%2^L=k.val%2^L := Nat.ModEq.cancel_left_of_coprime c
      (Nat.ModEq.add_left_cancel' (run x K) h)
    rw [Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt k.isLt] at w
    exact Fin.ext w
  obtain ⟨t,h⟩ := Finite.surjective_of_injective inj ⟨0,Nat.two_pow_pos _⟩
  exact ⟨t.val,t.isLt,congrArg Fin.val h⟩

theorem idle (p : x%2^L=0) (b : m≤L) : odds x m=0 := by
  obtain ⟨q,h⟩ := Nat.dvd_of_mod_eq_zero p
  rw [h,show 2^L*q=0+2^m*(2^(L-m)*q) by rw [←mul_assoc,←pow_add,Nat.add_sub_of_le b,zero_add],
    (DeepFork.shadow ..).1,(ExplicitStart.zeroPair _).2]

theorem shadow (x q : ℕ) (h : m≤K) :
    odds (x+2^K*q) m=odds x m ∧
    run (x+2^K*q) m=run x m+(2^(K-m)*3^odds x m)*q := by
  rw [show 2^K*q=2^m*(2^(K-m)*q) by rw [←mul_assoc,←pow_add,Nat.add_sub_of_le h]]
  refine ⟨(DeepFork.shadow ..).1,?_⟩
  rw [(DeepFork.shadow ..).2];ring

theorem rise (x k : ℕ) : run x k≤2^k*x := by
  induction k with
  | zero => simp [run]
  | succ i ih =>
    rw [run,pow_succ',mul_assoc]
    have r : T (run x i)≤2*run x i := by unfold T;split <;>omega
    omega

theorem unpack (l : m≤K) (r : n≤K)
    (a : 2^K*x<q) (b : 2^K*y<q)
    (e : run (x+2^K*q) m=run (y+2^K*q) n) :
    m=n ∧ odds x m=odds y n ∧ run x m=run y n := by
  rw [(shadow _ _ l).2,(shadow _ _ r).2] at e
  have w := (rise x m).trans_lt ((Nat.mul_le_mul_right x (Nat.pow_le_pow_right (by decide) l)).trans_lt a)
  have z := (rise y n).trans_lt ((Nat.mul_le_mul_right y (Nat.pow_le_pow_right (by decide) r)).trans_lt b)
  have u : 2^(K-m)*3^odds x m=2^(K-n)*3^odds y n := by
    rcases lt_trichotomy (2^(K-m)*3^odds x m) (2^(K-n)*3^odds y n) with c|c|c
    · have f := Nat.mul_le_mul_right q (Nat.succ_le_of_lt c);rw [Nat.succ_mul] at f;omega
    · exact c
    have f := Nat.mul_le_mul_right q (Nat.succ_le_of_lt c);rw [Nat.succ_mul] at f;omega
  have odd (n : ℕ) : Odd ((3:ℕ)^n) := Odd.pow (by decide : Odd (3:ℕ))
  obtain ⟨g,i⟩ := Erdos1135.Tao.two_pow_mul_odd_cancel (odd _) (odd _) u
  rw [u] at e
  exact ⟨by omega,Nat.pow_right_injective (by decide : 1<3) i,by omega⟩

theorem freeze (p : 2^48≤j) (s : V⊆pool j) (h : Common j (31720*j) V)
    (g : V.Nonempty) (L : ℕ) :
    ∃ u<2^L,∀ i∈V,∀ k∈V,∀ m,0<m → m≤40000*j+L →
    odds (X j i+2^(40000*j)*u) m < odds (X j k+1+2^(40000*j)*u) m := by
  let K := 40000*j
  obtain ⟨v,W⟩ := g
  obtain ⟨u,b,d⟩ := mod_pre (X j v) K L
  refine ⟨u,b,?_⟩
  intro i I k Z m l r
  by_cases e : m≤K
  · rw [(shadow _ _ e).1,(shadow _ _ e).1]
    exact StripCoupledDual.skew p (s I) (s Z) l e
  have q := after h I W (by decide : 0≤1) (le_refl K)
  simp only [Nat.add_zero] at q
  have f : run (X j i+2^K*u) K%2^L=0 := by
    rw [(DeepFork.shadow ..).2,q.1,q.2,←(DeepFork.shadow ..).2]
    exact d
  have z := idle f (by unfold K at *;omega : m-K≤L)
  have t := StripCoupledDual.skew p (s I) (s Z) (by omega : 0<40000*j) le_rfl
  rw [←Nat.add_sub_of_le (by omega : K≤m),ChargeLanding.splitOdds,
    ChargeLanding.splitOdds,(DeepFork.shadow ..).1,(DeepFork.shadow ..).1,z]
  exact lt_of_lt_of_le (by simpa using t) (Nat.le_add_right ..)

#print axioms unpack
#print axioms freeze
end
end StripCoupledLift
