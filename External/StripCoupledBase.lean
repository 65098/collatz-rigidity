-- Lean 4.30.0-rc2. Independent finite control on original adjacent sources.
import ExplicitStart
import StripCross
import GuardPackSpace
import GuardDualFuture
namespace StripCoupledBase
open Clock24 CrossScale GateTest FloorVisits Finset Classical StripPrice GuardClockTail
noncomputable section
variable {j x y u v a b t m n i : ℕ}

def X (j t : ℕ) := 2^(4000*j)+2^(40*j)*t
def pool (j : ℕ) := range (2^(1800*j)) \
  (miss (1800*j) (40*j) (2^(4000*j)) ∪ miss (1800*j) (40*j) (2^(4000*j)+1))

theorem large (p : 256≤j) : 2^(1800*j)≤2*(pool j).card := by
  let n := 1800*j
  have e : (8:ℝ)≤Real.exp ((n:ℝ)/32768) := by
    have h : 8*32768≤n := by unfold n;omega
    have l : (8:ℝ)*32768≤n := by exact_mod_cast h
    linarith [Real.add_one_le_exp ((n:ℝ)/32768)]
  have w (x : ℕ) : 4*(miss n (40*j) x).card≤2^n := by
    have t : 4*((miss n (40*j) x).card:ℝ)≤2^n := by
      linarith only [mul_le_mul_of_nonneg_left e (Nat.cast_nonneg (α:=ℝ) (miss n (40*j) x).card),scarce n (40*j) x]
    exact_mod_cast t
  let A := miss n (40*j) (2^(4000*j))
  let B := miss n (40*j) (2^(4000*j)+1)
  have h : range (2^n) ⊆ pool j ∪ (A∪B) := by
    intro i I
    by_cases a : i∈A∪B
    · exact mem_union_right _ a
    exact mem_union_left _ (mem_sdiff.mpr ⟨I,a⟩)
  have c := (card_le_card h).trans ((card_union_le ..).trans (Nat.add_le_add_left (card_union_le A B) _))
  rw [card_range] at c
  have q : 4*A.card≤2^n := w _
  have s : 4*B.card≤2^n := w _
  change 2^n≤_
  omega

theorem init (c : a≤1) (l : t<2^(1800*j)) :
    2^(4000*j)≤X j t+a ∧ X j t+a≤2^(4000*j)+2^(1840*j) ∧ odds (X j t+a) (40*j)≤20*j := by
  have p := Nat.mul_le_mul_left (2^(40*j)) (show t+1≤2^(1800*j) from l)
  rw [Nat.mul_succ,←pow_add,show 40*j+1800*j=1840*j by omega] at p
  have := Nat.two_pow_pos (40*j)
  unfold X
  refine ⟨by omega,by omega,?_⟩
  rw [show 2^(4000*j)+2^(40*j)*t+a=a+2^(40*j)*(2^(3960*j)+t) by
    rw [mul_add,←pow_add,show 40*j+3960*j=4000*j by omega];omega,(DeepFork.shadow ..).1]
  rcases show a=0 ∨ a=1 by omega with rfl|rfl
  · rw [(ExplicitStart.zeroPair _).2];omega
  rw [show 40*j=2*(20*j) by omega,(ExplicitStart.onePair _).2]

theorem regular (s : t∈pool j) (c : a≤1) :
    ¬breach (1800*j) (run (X j t+a) (40*j)) (1800*j) := by
  obtain ⟨l,u⟩ := mem_sdiff.mp s
  intro e
  apply u
  rcases show a=0 ∨ a=1 by omega with rfl|rfl
  · exact mem_union_left _ (mem_filter.mpr ⟨l,e⟩)
  rw [X,add_right_comm] at e
  exact mem_union_right _ (mem_filter.mpr ⟨l,e⟩)

theorem sum (s : t∈pool j) (c : a≤1) : odds (X j t+a) (1840*j)≤928*j := by
  have p := (init c (mem_range.mp (mem_sdiff.mp s).1)).2.2
  have q := regular s c
  unfold breach at q
  push Not at q
  have := q (1800*j) le_rfl
  rw [show 1840*j=40*j+1800*j by omega,ChargeLanding.splitOdds]
  omega

theorem little (p : 256≤j) : 1840*j+4<2^j := by
  induction j, p using Nat.le_induction with
  | base => decide
  | succ j l ih => rw [pow_succ];omega

theorem arrive (p : 256≤j) (s : t∈pool j) (c : a≤1) :
    ∃ m≤1840*j,Landing (2^(3640*j)) (X j t+a) (run (X j t+a) m) m := by
  let z := X j t+a
  have r : 3^odds z (1840*j)≤2^(1472*j) := by
    apply (Nat.pow_le_pow_right (by decide : 0<3) (sum s c)).trans
    rw [pow_mul,pow_mul]
    apply Nat.pow_le_pow_left
    rw [show (928:ℕ)=29*32 by decide,show (1472:ℕ)=46*32 by decide,pow_mul,pow_mul]
    exact Nat.pow_le_pow_left (by decide : 3^29≤2^46) _
  have e : z≤2^(4000*j+1) := by
    have := (init c (mem_range.mp (mem_sdiff.mp s).1)).2.1
    have := Nat.pow_le_pow_right (by decide : 0<2) (show 1840*j≤4000*j by omega)
    rw [pow_succ];unfold z;omega
  have y : ∃ i≤1840*j,run z i≤2^(3640*j) := by
    by_contra! n
    have w : GuardDualFuture.High 1 z (1840*j) := by
      intro i u
      have := little p
      have q := Nat.pow_le_pow_right (by decide : 0<2) (show j≤3640*j by omega)
      have := n i u.le;omega
    have g := GuardDualFuture.loss (by decide) w
    rw [one_mul] at g
    have h := g.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul r e))
    have i := Nat.mul_lt_mul_of_pos_left (n _ le_rfl) (Nat.two_pow_pos (1840*j))
    apply (i.trans_le h).not_ge
    rw [show (1:ℕ)+1=2^1 by decide,←pow_add,←pow_add,←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨u,l,r⟩ := y
  obtain ⟨m,i,g⟩ := FloorUnion.least (P:=fun i => run z i≤2^(3640*j)) ⟨u,r⟩
  exact ⟨m,(g u r).trans l,rfl,i,fun i w => lt_of_not_ge fun e => w.not_ge (g i e)⟩
#print axioms large
#print axioms arrive
end
end StripCoupledBase
