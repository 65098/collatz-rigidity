-- Lean 4.30.0-rc2. Large boxes of actual columns, with an explicit cost.
import GuardLinkJumpBox
import GuardWalkMass
namespace GuardLinkJumpGrid
open GuardLinkJump GuardLinkJumpSafe GuardLinkJumpMove GuardLinkJumpBox GuardLinkJumpBatch
open ForestPoolPairs IslandPortRatioPoolWord IslandPortRatioPoolMatch IslandPortRatioPalette
open IslandPortRatioRelay GuardDualTable Finset Classical StripTriStamp
noncomputable section
variable {n w O T d : ℕ} {P Q : Pair n}
def size (n w : ℕ) := 6*(n+2)^6/(w+1)+1
theorem large (p : real P) {r : ℕ} (l : size n w ^ 2*r < (n+1)*2) :
    ∃ a b, r < #{i : Arm n | Box P a b w i} := by
  let f : Arm n → ℕ × ℕ := fun i => (oddN P i/(w+1),timeN P i/(w+1))
  have h := p.1.2.2.2.2.2.2.1 P.v p.2.2
  have g : Ok (row P) := h.2.2.1.1
  have mem (i : Arm n) (_ : i∈univ) : f i ∈ range (size n w) ×ˢ range (size n w) := by
    have e := g.2 i.1
    have c : timeN P i≤6*(n+2)^6 := by
      apply le_trans _ (Nat.mul_le_mul_left 6 e.1.2)
      unfold timeN
      split
      · exact e.2.2.2.2.2.1
      exact e.2.2.2.2.1
    have a : oddN P i≤timeN P i := by
      unfold oddN timeN
      split <;> exact GuardWalkMass.oddsLe _ _
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (a.trans c))),
      mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right c))⟩
  let B := range (size n w) ×ˢ range (size n w)
  let C := fun v => univ.filter fun i => f i=v
  have ex : ∃ v∈B, r<(C v).card := by
    by_contra! e
    have sub : (univ : Finset (Arm n)) ⊆ B.biUnion C := fun i t =>
      mem_biUnion.mpr ⟨f i,mem i t,mem_filter.mpr ⟨t,rfl⟩⟩
    have z := (card_le_card sub).trans (card_biUnion_le.trans (sum_le_card_nsmul _ _ _ e))
    exact l.not_ge (by simpa [B,Arm,Col,pow_two] using z)
  obtain ⟨⟨a,b⟩,_,z⟩ := ex
  refine ⟨(w+1)*a,(w+1)*b,z.trans_le (card_le_card ?_)⟩
  intro i t
  have u := (mem_filter.mp t).2
  have v (x y : ℕ) (q : x/(w+1)=y) : (w+1)*y≤x ∧ x≤(w+1)*y+w := by
    subst y
    have := Nat.mod_add_div x (w+1)
    have := Nat.mod_lt x (by omega : 0<w+1)
    omega
  exact mem_filter.mpr ⟨mem_univ _,(v _ _ (congrArg Prod.fst u)).1,
    (v _ _ (congrArg Prod.fst u)).2,v _ _ (congrArg Prod.snd u)⟩
theorem test {x y X Y : ℕ} (a : rule P Q x y X Y d) (l : 3*w≤d)
    {i j : Arm n} (h : Box P O T w i) (g : Box P O T w j)
    (b : changeAt P Q x y X Y i.1 i.2) :
    changeAt P Q x y X Y j.1 j.2 ↔
      weight P O T w i*(slot P x y j.1 j.2).Y =
      weight P O T w j*(slot P x y i.1 i.2).Y := by
  apply a _ _ _ _ b _ _ (factor g x y).1 (factor h x y).1 (same h g x y)
  have q : (1:ℤ) ≤ radix n := by exact_mod_cast (show 1≤radix n from Nat.two_pow_pos _)
  exact (min_le_left _ _).trans ((factor g x y).2.1.trans
    ((pow_le_pow_right₀ (by decide) l).trans (le_mul_of_one_le_right (by positivity) q)))
#print axioms large
#print axioms test
end
end GuardLinkJumpGrid
