import EventualMinimum
import GuardRankNoise
import ForestMenuResidual
import IslandPortDigitCut
import AllClockPencil

namespace LeftAcceptance
open CrossScale Clock24 OddCharge GuardRankNoise
theorem oneRegular {R x y n k : ℕ} (q : Regular R y n)
    (e : odds y n=odds x n+k) (l : y≤x+1) :
    run y n≤3^k*run x n+(n+1)*2^(2*R) := by
  have small : 3^odds y n≤2^(n+2*R) := by
    calc
      _ ≤ 4^odds y n := Nat.pow_le_pow_left (by decide) _
      _ = 2^(2*odds y n) := by rw [pow_mul]; rfl
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by have := q n le_rfl; omega)
  have u := GuardRankNoise.upper q
  have a := Nat.mul_le_mul_left (3^odds y n) l
  rw [Nat.mul_succ] at a
  have m := Nat.mul_le_mul_left (3^k) (ordered x n)
  unfold OddCharge.base top at u m
  rw [← mul_assoc,← pow_add,add_comm k,← e,mul_left_comm] at m
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos n)
  rw [mul_add, mul_left_comm (2^n) (n+1), ←pow_add, Nat.succ_mul]
  omega

open ForestMenuEnergy GuardSourceTower ForestMenuResidual GuardBloomCost Filter Finset Classical
theorem emptyExact (K : ℕ → ℕ → ℕ → ℕ) (A : ℕ → ℕ)
    (C : ℕ → ℕ → ℕ → Finset ℕ) (Z : ℕ → ℕ → ℕ → ℕ → StripAnchor.Table) (H : ℕ) :
    valid K A C Z H (fun _ _ => ∅) ∧
    ForestMenuResidual.residual K A C Z H (fun _ _ => ∅) = farSum K A C Z H := by
  constructor
  · intro j _ y _
    exact ⟨empty_subset _,fun _ _ v => by simp at v⟩
  · unfold ForestMenuResidual.residual
    simp only [sdiff_empty]
    rfl

theorem massEven {b : ℕ} (p : 0<b) (e : b%2=0) : EventualMinimum.mass b=0 := by
  have h (x : ℕ) : FloorAtomTail.minimum x ≠ b := by
    intro u
    have t : FloorAtomTail.minimum x ≤ T (FloorAtomTail.minimum x) :=
      FloorAtomTail.permanent x 1
    rw [u] at t
    unfold T at t
    simp [e] at t
    omega
  apply tendsto_nhds_unique (EventualMinimum.point b)
  have z : (FloorLaw.freq fun x => FloorAtomTail.minimum x=b) = fun _ => 0 := by
    funext i
    simp [FloorLaw.freq,h]
  rw [z]
  exact tendsto_const_nhds

theorem shellRate (j : ℕ) :
    (((IslandPortDigitCut.bad j).filter fun x => 2^j≤x).card:ℝ)/2^j ≤ 2/((j:ℝ)+1)^2 := by
  have u := Nat.mul_le_mul_right ((j+1)^2) (card_le_card (filter_subset (fun x => 2^j≤x) (IslandPortDigitCut.bad j)))
  have v := u.trans (IslandPortDigitCut.cap j)
  rw [pow_succ 2 j,mul_comm (2^j) 2] at v
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast v

open AllClockPencil StripLines StripClock IslandLadderLog GuardClockReuse
open ScaleMatching ScaleFloor GateTest StripMesh GuardClockBands GuardClockMeshCut
open StripClockCost IslandPortCharge IslandPortPhase
theorem commonLine {h n : ℕ} {T : Finset (ℕ × ℕ)} (g : Locked h n T) :
    ∃ t ∈ palette h, ∃ a : ℝ, 1/2 ≤ a ∧ a ≤ 2 ∧ ∃ I J A B : ℕ,
    ∀ p ∈ T, OnLine h n p t a ∧ ∃ x, x<2*2^h ∧ keep h x ∧ I≤6*h ∧ J≤6*h ∧
      Cell h (step h) (h-(n+step h)) ((h-n).sqrt^2) 0 p.1 I x ∧
      Cell h (step h) (h-(n+step h)) ((h-n).sqrt^2) 1 p.2 J x ∧
      a=factor (h-n) x I J ∧ odds x I=A ∧ odds (x+1) J=B := by
  obtain ⟨t,mt,a,l,u,I,J,A,B,f⟩ := g
  refine ⟨t,mt,a,l,u,I,J,A,B,fun p hp => ?_⟩
  obtain ⟨x,r,s,i,j,c,d,e,v,b,w,z,o,q⟩ := f p hp
  exact ⟨⟨x,I,J,r,s,i,j,c,d,e,v,b,w,z⟩,x,r,s,i,j,c,d,b,o,q⟩
#print axioms oneRegular
#print axioms emptyExact
#print axioms massEven
#print axioms shellRate
#print axioms commonLine
end LeftAcceptance
