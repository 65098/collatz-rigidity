-- Lean 4.30.0-rc2. Independent finite control on original adjacent sources.
import StripCoupledLift
namespace StripCoupledEscape
open Clock24 CrossScale GateTest FloorVisits Finset Classical StripPrice GuardClockTail
noncomputable section
variable {j x y u v a b t m n i : ℕ}

open StripCoupledWide StripCoupledGroup StripCoupledDelay StripCoupledLift
variable {V S : Finset ℕ} {L R q K : ℕ}
def Long (j L d : ℕ) (V S : Finset ℕ) :=
  (∀ i∈V,∀ k∈V,∀ m≤40000*j+L,∀ n≤40000*j+L,
    run (X j i+d) m≠run (X j k+d+1) n) ∧
  (∀ i∈V,∀ k∈V,∀ a≤1,∀ m≥40000*j,
    run (X j i+d+a) m=run (X j k+d+a) m ∧ odds (X j i+d+a) m=odds (X j k+d+a) m) ∧
  (∀ i∈S,∀ t∈S,i≠t → ∀ a≤1,∀ m≤39800*j,∀ n≤39800*j,
    run (X j i+d+a) m≠run (X j t+d+a) n)

theorem persist (c : Common j b V) (h : i∈V) (k : t∈V) (l : a≤1) (v : 40000*j≤m) (u : ℕ) :
    run (X j i+2^(40000*j)*u+a) m=run (X j t+2^(40000*j)*u+a) m ∧
    odds (X j i+2^(40000*j)*u+a) m=odds (X j t+2^(40000*j)*u+a) m := by
  obtain ⟨e,g⟩ := after c h k l (le_refl (40000*j))
  rw [add_right_comm (X j i),add_right_comm (X j t),←Nat.add_sub_of_le v,shifted,shifted,
    ChargeLanding.splitOdds,ChargeLanding.splitOdds,(DeepFork.shadow ..).2,(DeepFork.shadow ..).2,
    (DeepFork.shadow ..).1,(DeepFork.shadow ..).1,e,g]
  exact ⟨rfl,rfl⟩

theorem shift (p : 2^48≤j) (s : V⊆pool j) (h : Common j (31720*j) V)
    (g : V.Nonempty) (a : Avoid j V) (d : S⊆V) (f : delay j S) (L R : ℕ) :
    ∃ u, R<u ∧ Long j L (2^(40000*j)*u) V S := by
  obtain ⟨w,_,q⟩ := freeze p s h g L
  let H := 40000*j
  let K := H+L
  let Z := fun i => X j i+2^H*w
  let M := R+1+∑ i∈V,2^K*(Z i+1)
  let u := w+2^L*M
  have b (i) (I : i∈V) (l) (c : l≤1) : 2^K*(Z i+l)<M := by
    have v := single_le_sum (f:=fun i => 2^K*(Z i+1)) (s:=V) (fun _ _ => Nat.zero_le _) I
    have t := Nat.mul_le_mul_left (2^K) (Nat.add_le_add_left c (Z i))
    dsimp only at v
    unfold M;omega
  have i0 (i) (I : i∈V) : 2^K*Z i<M := by simpa using b i I 0 (by decide)
  have m0 : R<u := by
    have := Nat.le_mul_of_pos_left M (Nat.two_pow_pos L)
    unfold u M at *;omega
  have e (i) : X j i+2^H*u=Z i+2^K*M := by
    unfold u Z K
    rw [mul_add,←mul_assoc,←pow_add,add_assoc]
  refine ⟨u,m0,?_,fun _ I _ J _ l _ v => persist h I J l v u,?_⟩
  · intro i I k J m l n v y
    rw [e i,e k,add_right_comm (Z k)] at y
    obtain ⟨rfl,o,r⟩ := unpack l v (i0 i I) (b k J 1 le_rfl) y
    rcases Nat.eq_zero_or_pos m with rfl|m0
    · have z := a i I k J 0 (by omega) 0 (by omega)
      rw [run,run] at z
      rw [run,run] at r
      unfold Z at r;omega
    have g0 := q i I k J m m0 l
    unfold Z H at o
    rw [add_right_comm (X j k)] at o
    exact g0.ne o
  intro i I t T ne l c m v n y z
  rw [e i,e t,add_right_comm (Z i),add_right_comm (Z t)] at z
  obtain ⟨rfl,o,r⟩ := unpack (by unfold K H;omega : m≤K) (by unfold K H;omega : n≤K)
    (b i (d I) _ c) (b t (d T) _ c) z
  have P : m≤H := by unfold H;omega
  unfold Z at o r
  rw [add_right_comm (X j i),add_right_comm (X j t)] at o r
  rw [(shadow _ _ P).1,(shadow _ _ P).1] at o
  rw [(shadow _ _ P).2,(shadow _ _ P).2,o] at r
  exact f i I t T ne l c m v m y (Nat.add_right_cancel r)

theorem result (p : 2^48≤j) :
    ∃ V⊆pool j,2^(8268*j)<V.card ∧ Common j (31720*j) V ∧ Avoid j V ∧ Late j V ∧
      (∃ U⊆V,2^(3582*j)<U.card ∧ Common j (36400*j) U) ∧
      ∃ S⊆V,2^(7*j)<S.card ∧ delay j S ∧
      ∀ L R : ℕ,∃ u, R<u ∧ Long j L (2^(40000*j)*u) V S := by
  obtain ⟨V,s,l,h,a,r,_,g,S,d,f,v⟩ := model p
  exact ⟨V,s,l,h,a,r,g,S,d,f,v,shift p s h (card_pos.mp ((Nat.two_pow_pos _).trans l)) a d v⟩
#print axioms shift
#print axioms result
end
end StripCoupledEscape
