-- Lean 4.30.0-rc2. The two alternatives have different costs, hence different packing rates.
import StripPoolChoice
namespace StripPoolPacking
open GuardDualTable GuardLinkFan ForestGateFamily Finset Classical GateTest Filter
open StripPoolFork StripPoolTrace StripPoolSample StripPoolCharge StripPoolChoice
noncomputable section
variable {n : ℕ}
def countA (n : ℕ) := 2^(19*height n/1000)
def countB (n : ℕ) := 2^(989*height n/1000)
theorem prices (a : 2^128≤n) :
    countA n*(costA n*fee n)≤room n/2 ∧ countB n*(costB n*fee n)≤room n/2 := by
  have b : 1000*(20*(n+2)+100) ≤ height n := by
    rw [height,Nat.le_div_iff_mul_le (by decide : 0<10)]
    have l : 1000≤n := by omega
    clear a
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le l
    ring_nf;omega
  have e : M n+1≤2^(6*(n+2)+3) := by
    have v := Nat.pow_le_pow_left (Nat.lt_two_pow_self : n+2<2^(n+2)).le 6
    have w := Nat.pow_pos (Nat.two_pow_pos (n+2)) (n:=6)
    rw [pow_add,pow_mul'];unfold M;omega
  have p : fee n≤2^((n+1)+(1+(6*(n+2)+3))) := by
    rw [pow_add,pow_add 2 1]
    exact Nat.mul_le_mul (Nat.lt_two_pow_self : n+1<2^(n+1)).le (Nat.mul_le_mul_left 2 e)
  have u : costA n≤2^(n/16+97*height n/100+1) := by
    rw [pow_succ,pow_add]
    have s := Nat.mul_le_mul_left (2^(n/16)) (Nat.sub_le (N n) 1)
    have z := Nat.mul_pos (Nat.two_pow_pos (n/16)) (show 0<N n from Nat.two_pow_pos _)
    unfold costA N at *;omega
  have v : costB n≤2^(n/16+3) := by
    rw [pow_add];unfold costB;have := Nat.two_pow_pos (n/16);omega
  constructor
  · apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul u p)).trans
    rw [Nat.le_div_iff_mul_le (by decide : 0<2),countA,room,←pow_add,←pow_add,←pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul v p)).trans
  rw [Nat.le_div_iff_mul_le (by decide : 0<2),countB,room,←pow_add,←pow_add,←pow_succ]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem split (h : Ready n) :
    Packs (countA n) (Broad (n:=n)) ∨ Packs (countB n) (Twin (n:=n)) := by
  have p := prices h.1
  by_cases q : ∀ U : Finset ℕ,U.card≤room n/2 →
      ∃ Q : FanData n, Good Q ∧ ¬Large Q ∧ U⊆Q.U
  · right
    apply StripPoolSample.pack h.1 _ p.2
    intro U u
    obtain ⟨Q,g,b,l⟩ := q U u
    obtain ⟨I,r,k,c⟩ := twin g b
    exact ⟨(Q,I),⟨g,r⟩,k,c,l⟩
  left
  push Not at q
  obtain ⟨U,u,d⟩ := q
  apply StripPoolSample.pack h.1 _ p.1
  intro V v
  obtain ⟨F,j,r,k,L,R,z,D,g⟩ := h.2 (U∪V)
  let Q : FanData n := ⟨U∪V,F,j,r,k,L,R,z,D⟩
  have c : (U∪V).card≤room n := (card_union_le ..).trans (by omega)
  have b : Good Q := ⟨c,g⟩
  have m : Large Q := of_not_not fun t => d Q b t subset_union_left
  obtain ⟨I,o,f,y⟩ := broad m
  exact ⟨(Q,I),⟨b,o⟩,f,y,subset_union_right⟩

theorem forced (bad : ∃ x,0<x ∧ ¬Converges x) :
    ∃ᶠ n in atTop, Packs (countA n) (Broad (n:=n)) ∨ Packs (countB n) (Twin (n:=n)) :=
  (StripPoolFork.forced bad).mono (fun _ h => split h)

#print axioms prices
#print axioms split
#print axioms forced
end
end StripPoolPacking
