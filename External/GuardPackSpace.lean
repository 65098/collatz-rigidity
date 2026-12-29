-- Lean 4.30.0-rc2, column capacity with fixed clocks.
import GuardPackClock
import GuardPeakClock
import OddCharge
namespace GuardPackSpace
open GuardPackShape GuardPackClock ForestGateFamily Filter Finset Classical GateTest FloorVisits
open CrossScale Clock24 IslandPortPostFork IslandPortDigitGate
noncomputable section
theorem line {x b z m o : ℕ} (p : Landing (2^b) x z m) (e : odds x m=o) :
    3^o*x≤2^m*z ∧ 2^m*z≤3^o*x+2^m*o := by
  have v := OddCharge.ordered x m
  unfold OddCharge.base OddCharge.top at v
  rw [p.1,e] at v
  refine ⟨v,?_⟩
  have r := GuardPeakClock.loss (a:=2^b) (y:=x) m (fun i t => (p.2.2 i t).le)
  rw [p.1,e] at r
  apply Nat.le_of_mul_le_mul_left _ (show 0<3*2^b by positivity)
  rw [mul_add]
  apply r.trans
  apply Nat.add_le_add_left
  have g : z≤3*2^b := p.2.1.trans (by omega)
  exact (Nat.mul_le_mul_left o (Nat.mul_le_mul_left (2^m) g)).trans_eq (by ring)

theorem window {x y b j z v m o s : ℕ} (p : Landing (2^b) x z m) (e : odds x m=o)
    (q : Landing (2^b) y v m) (f : odds y m=o) (l : 2^j≤y) (d : x≤y+2^s) :
    z≤v+2^(b+s-j)+o := by
  have u := (Nat.mul_le_mul_left (3^o) l).trans ((line q f).1.trans
    (Nat.mul_le_mul_left (2^m) q.2.1))
  have g : 3^o*2^s≤2^m*2^(b+s-j) := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos j)
    rw [mul_right_comm,mul_assoc (2^m),← pow_add]
    apply (Nat.mul_le_mul_right _ u).trans
    rw [mul_assoc,← pow_add]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos m)
  apply (line p e).2.trans
  rw [mul_add (2^m),mul_add (2^m)]
  apply Nat.add_le_add_right
  exact (Nat.mul_le_mul_left _ d).trans (by rw [mul_add];exact Nat.add_le_add (line q f).1 g)
theorem lower {j x : ℕ} (p : x∈pool j) : 2^j≤x ∧ OrbitWindows.Boundary x :=
  by
    have a := (mem_sdiff.mp p).1
    have b := (mem_filter.mp a).1
    have c := (mem_filter.mp b).1
    exact (mem_filter.mp c).2
def room (n j o : ℕ) := 2^(height n + start n - j)+o
theorem capacity {n b j m o : ℕ} {S : Finset ℕ} {x z : ℕ → ℕ}
    (p : ∀ i∈S, x i<2^start n ∧ x i+offset n b j ∈pool j ∧
      Landing (2^height n) (x i+offset n b j) (z i) m ∧ odds (x i+offset n b j) m=o)
    (u : Set.InjOn z S) : S.card≤room n j o+1 := by
  by_cases e : S.Nonempty
  · obtain ⟨k,a,l⟩ := exists_min_image S z e
    obtain ⟨_,y,q,f⟩ := p k a
    have h : S.image z ⊆ Icc (z k) (z k+room n j o) := by
      intro v g
      obtain ⟨i,t,rfl⟩ := mem_image.mp g
      obtain ⟨r,_,w,c⟩ := p i t
      refine mem_Icc.mpr ⟨l i t,?_⟩
      rw [room,← add_assoc]
      exact window w c q f (lower y).1 (by omega)
    rw [← card_image_iff.mpr u]
    exact (card_le_card h).trans (by rw [Nat.card_Icc];omega)
  simp [not_nonempty_iff_eq_empty.mp e]

theorem column {n b j m o : ℕ} {S I : Finset ℕ} {x : ℕ → ℕ} {f : ℕ → Finset ℕ}
    (v : j∈I) (r : ∀ i∈S,x i<2^start n ∧ row n b I (x i) (f i))
    (d : ∀ i∈S, ∀ k∈S, i≠k →
      Disjoint ((f i).biUnion (trace (extra n+1))) ((f k).biUnion (trace (extra n+1))))
    (l : ∀ i∈S, ∃ z∈f i, Landing (2^height n) (x i+offset n b j) z m ∧
      odds (x i+offset n b j) m=o) : S.card≤room n j o+1 := by
  choose! z h using l
  apply capacity (b:=b) (m:=m) (x:=x) (z:=z)
  · intro i t
    obtain ⟨g,_,_,_,a,_⟩ := r i t
    exact ⟨g,(a j v).1,(h i t).2⟩
  intro i t k w e
  by_contra y
  have a (i) (t : i∈S) : z i∈(f i).biUnion (trace (extra n+1)) :=
    mem_biUnion.mpr ⟨_,(h i t).1,mem_image.mpr ⟨0,mem_range.mpr (Nat.succ_pos _),rfl⟩⟩
  exact disjoint_left.mp (d i t k w y) (a i t) (e.symm ▸ a k w)
#print axioms line
#print axioms column
end
end GuardPackSpace
