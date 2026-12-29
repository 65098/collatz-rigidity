-- Lean 4.30.0-rc2. Protect the pivot plus a large prescribed set of actual nonpivot rows.
import StripPoolReal
import IslandPortRatioPoolWord
namespace StripPoolPolicy
open GuardDualTable GuardLinkFan ForestGateFamily Finset Classical GateTest Filter
open StripPoolFork StripPoolTrace StripPoolSample StripPoolCharge StripPoolAfter StripPoolBeyond
open IslandPortRatioPoolWord IslandPortRatioPoolMatch ForestPoolPairs
noncomputable section
variable {n : ℕ}
def count (n : ℕ) := 2^(52*height n/1000)
def num (n : ℕ) := 2^(937*height n/1000)
def pivot (Q : FanData n) := Q.F.v Q.k
def peer (Q : FanData n) : Pair n := ⟨Q.U,Q.F,Q.j,Q.r,Q.k,Q.L,Q.R,Q.z,Q.D,pivot Q⟩
theorem peerReal {Q : FanData n} (p : Good Q) : real (peer Q) :=
  ⟨p.2,p.1,p.2.2.2.2.2.1.2.1⟩
def sample (Q : FanData n) (W : Finset ℕ) : Sample n :=
  (Q,(insert (rowPort (peer Q)).i W).image fun i => (pivot Q,i))
def Policy (n : ℕ) := FanData n → Finset ℕ → Prop
def Can (pol : Policy n) := ∀ Q : FanData n, Good Q →
  ∃ W⊆rows (peer Q), W.card=num n ∧ pol Q W
def Done (pol : Policy n) (P : Sample n) := ∃ W⊆rows (peer P.1),
  W.card=num n ∧ pol P.1 W ∧ P=sample P.1 W

theorem prices (a : 2^128≤n) :
    count n*((num n+1)*fee n)*factor n≤room n/2 := by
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
  have u : num n+1 ≤ 2^(937*height n/1000+1) := by
    unfold num;rw [pow_succ];have := Nat.two_pow_pos (937*height n/1000);omega
  apply (Nat.mul_le_mul_right (factor n) (Nat.mul_le_mul_left _ (Nat.mul_le_mul u p))).trans
  rw [Nat.le_div_iff_mul_le (by decide : 0<2),count,room,factor,←pow_add,←pow_add,←pow_add,←pow_succ]
  exact Nat.pow_le_pow_right (by decide) (by unfold speed;omega)

theorem can (a : 2^128≤n) : Can (n:=n) (fun _ _ => True) := by
  intro Q g
  have p := peerReal g
  have u := (supply a p).2.trans (show (words (peer Q)).card≤(rows (peer Q)).card from card_image_le)
  have l := (StripPreSpan.size a (g.2.1.2 0).1).1
  have b : num n<N n := Nat.pow_lt_pow_right (by decide : 1<2) (by omega)
  obtain ⟨W,t,s⟩ := le_card_iff_exists_subset_card.mp ((Nat.le_sub_one_of_lt b).trans u)
  exact ⟨W,t,s,trivial⟩
theorem rich (h : Ready n) {pol : Policy n} (p : Can pol) : Rich (count n) (Done pol) := by
  apply StripPoolBeyond.pack h.1 _ (prices h.1)
  intro U u
  obtain ⟨F,j,r,k,L,R,z,D,g⟩ := h.2 U
  let Q : FanData n := ⟨U,F,j,r,k,L,R,z,D⟩
  have b : Good Q := ⟨by change U.card≤room n;omega,g⟩
  obtain ⟨W,t,l,d⟩ := p Q b
  refine ⟨sample Q W,⟨b,?_⟩,⟨W,t,l,d,rfl⟩,?_,Subset.rfl⟩
  · intro e v
    obtain ⟨i,m,rfl⟩ := mem_image.mp v
    have s := peerReal b
    refine ⟨s.2.2,?_⟩
    rcases mem_insert.mp m with rfl|c
    · exact (g.2.2.2.2.2.2.1 _ s.2.2).2.1
    exact (mem_erase.mp (t c)).2
  apply card_image_le.trans
  apply (card_insert_le ..).trans
  exact Nat.add_le_add_right l.le _
#print axioms prices
#print axioms can
#print axioms rich
end
end StripPoolPolicy
