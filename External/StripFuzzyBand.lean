-- Lean 4.30.0-rc2. Both anchors may vary throughout the full resolution interval.
import StripFuzzySpan
namespace StripFuzzyBand
open GuardLinkScale GuardDualTable GuardDualSlope GuardDualFuture ForestGateFamily
open ForestLateScale StripLoose GuardPackShape Finset Classical StripFuzzySpan ForestLateList
noncomputable section
variable {n : ℕ} {S : Finset ℕ} {F G : ℕ → Data n} {i k : ℕ}
def radius (n t : ℕ) := 2^(height n-cut n t)
def Hurt (x : ℕ) (X Y : Data n) (A : Anchor n) (j l : Col n) (t : Fin (last n+1)) :=
  Ok X ∧ Ok Y ∧ hit x X Y A j l (radius n t.val) ∧ Near (2^cut n t.val) (2^t.val) (X.z j) (Y.v l)
def Conflict (n x : ℕ) := ∃ X Y : Data n,∃ A j l t, Hurt x X Y A j l t
def Clear (F : Data n) := ∀ j b, ¬Conflict n (out F j b)
def price (n : ℕ) := height n-cut n 0 + width n+17
theorem single (a : 2^128≤n) (f : Base S F) (g : Base S G)
    {A : Anchor n} {j l : Col n} {t : Fin (last n+1)}
    (e : ∀ i∈S,Hurt i (F i) (G i) A j l t) : S.card≤2^price n := by
  let T := 2^t.val
  let B := den T
  let R := radius n t.val
  let W := (nums T).filter fun c => c≤8*B
  let V := fun c => S.filter (fun i => band (F i) (G i) j l c B R)
  have b : 0<B := by unfold B den GuardDualFuture.A;positivity
  have size1 : W.card≤2^(t.val+5) := by
    apply (card_filter_le ..).trans (le_trans (ForestLateList.size T) ?_)
    unfold T;rw [pow_add];have := Nat.two_pow_pos t.val;omega
  have size2 (c) (u : c∈W) : (V c).card≤span n R := by
    rcases (V c).eq_empty_or_nonempty with h|h
    · simp [h]
    let i := (V c).min' h
    have m : i∈V c := min'_mem _ h
    obtain ⟨v1,v2⟩ := mem_filter.mp m
    have sub : V c⊆Ico i (i+span n R) := by
      intro k z
      obtain ⟨w1,w2⟩ := mem_filter.mp z
      apply mem_Ico.mpr
      exact ⟨min'_le _ _ z,distance a f g v1 w1 (Nat.two_pow_pos _) b
        (mem_filter.mp u).2 (e i v1).2.2.1 (e k w1).2.2.1 v2 w2⟩
    simpa only [Nat.card_Ico,Nat.add_sub_cancel_left] using card_le_card sub
  have sub : S⊆W.biUnion V := by
    intro i u
    obtain ⟨p,q,_,h⟩ := e i u
    have z : 2^height n≤2^cut n t.val*R := by
      rw [show R=2^(height n-cut n t.val) by rfl,← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    obtain ⟨x,d,y,l,m,k,r,h1,h2⟩ := GuardLinkNear.cover (Nat.two_pow_pos _) z p q h
    obtain ⟨c,w,o⟩ := ForestLateList.mem d l k r
    have val : c≤8*B := by
      apply Nat.le_of_mul_le_mul_right _ m
      rw [← o,mul_right_comm 8]
      exact Nat.mul_le_mul_right _ k
    exact mem_biUnion.mpr ⟨c,mem_filter.mpr ⟨w,val⟩,mem_filter.mpr
      ⟨u,ForestLateCount.rescale m o h1 h2⟩⟩
  apply ((card_le_card sub).trans (card_biUnion_le.trans (sum_le_card_nsmul _ _ _ size2))).trans
  rw [smul_eq_mul]
  apply (Nat.mul_le_mul_right _ size1).trans
  unfold R radius StripFuzzySpan.span
  rw [← pow_add,← pow_add]
  have := t.isLt
  exact Nat.pow_le_pow_right (by decide) (by unfold price cut last at *;omega)
#print axioms single
end
end StripFuzzyBand
