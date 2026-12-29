-- Lean 4.30.0-rc2. Control experiment using actual trajectories, no colour assumptions.
-- The absolute size of a cross product cannot by itself force any Near.
import StripRichFamily
namespace StripNearTest
open GuardDualFuture ForestGateFamily ForestLateScale ForestLateList StripFuzzyBand
open StripFuzzyExtra StripFuzzySpan Finset Classical CrossScale Clock24
noncomputable section
variable {n : ℕ}

def shell (n : ℕ) := Ioc (2^(height n-1)) (2^height n)
def hits (n z t : ℕ) := (shell n).filter fun y =>
  ∃ x∈shell n, Around z x (reach n) ∧ Near (2^cut n t) (2^t) x y

theorem limit {x y : ℕ} (s : x∈shell n) (v : y∈shell n) {t}
    (b : Near (2^cut n t) (2^t) x y) :
    let B := den (2^t)
    let R := radius n t
    ∃ c∈nums (2^t),c≤8*B ∧ c*x≤B*y+24*B*R ∧ B*y≤c*x+24*B*R := by
  intro B R
  have p : 2^height n≤2^cut n t*R := by
    unfold R radius;rw [← pow_add];exact Nat.pow_le_pow_right (by decide) (by omega)
  have high {w} (a : w∈shell n) : 2^height n<2*w := by
    have l := (mem_Ioc.mp a).1
    apply lt_of_le_of_lt _ (Nat.mul_lt_mul_of_pos_left l (by decide : 0<2))
    rw [← pow_succ'];exact Nat.pow_le_pow_right (by decide) (by omega)
  have k : 1≤2^cut n t := Nat.two_pow_pos _
  obtain ⟨i,f,j,h,g,w,q,r⟩ := b
  have a0 := ratio k w q
  have b0 := ratio k g r
  obtain ⟨a',h1,h2⟩ := strip k p (high s) (mem_Ioc.mp v).2 a0 b0
  have b' := (strip k p (high v) (mem_Ioc.mp s).2 b0 a0).1
  have L {m i j T : ℕ} (a : i≤T) (b : j≤T) : A (odds m i) j∈list T :=
    mem_image.mpr ⟨(_,j),mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
      ((ForestGateFiber.oddCount m _).trans a)),mem_range.mpr (Nat.lt_succ_of_le b)⟩,rfl⟩
  obtain ⟨c,d,e⟩ := ForestLateList.mem (L f h) (L h f) a' b'
  have u : 0<A (odds y j) i := by unfold A;positivity
  refine ⟨c,d,?_,ForestLateCount.rescale u e h1 h2⟩
  apply Nat.le_of_mul_le_mul_right _ u
  rw [← e,mul_right_comm 8]
  exact Nat.mul_le_mul_right _ a'

theorem one (n z t : ℕ) (l : t≤last n) :
    (hits n z t).card ≤ 2^(height n-cut n 0+12) := by
  let R := radius n t
  let B := den (2^t)
  let V := fun c => (shell n).filter (fun y => c*z≤B*y+32*B*R ∧ B*y≤c*z+32*B*R)
  have pos : 0<B := by unfold B den A;positivity
  have sub : hits n z t⊆(nums (2^t)).biUnion V := by
    intro y u
    obtain ⟨v,x,w,e,p⟩ := mem_filter.mp u
    obtain ⟨c,m,b,h1,h2⟩ := limit w v p
    have g := grow l e
    change c≤8*B at b
    change c*x≤B*y+24*B*R at h1
    change B*y≤c*x+24*B*R at h2
    refine mem_biUnion.mpr ⟨c,m,mem_filter.mpr ⟨v,?_⟩⟩
    constructor <;> linarith only [h1,h2,Nat.mul_le_mul_right R b,
      Nat.mul_le_mul_left c g.1,Nat.mul_le_mul_left c g.2]
  have h (c) : (V c).card≤2^(height n-cut n t+7) := by
    rcases (V c).eq_empty_or_nonempty with m|m
    · simp [m]
    let y := (V c).min' m
    have k : y∈V c := min'_mem _ m
    have g : V c⊆Icc y (y+64*R) := by
      intro w u
      have := (mem_filter.mp k).2.1
      have b := (mem_filter.mp u).2.2
      refine mem_Icc.mpr ⟨min'_le _ _ u,?_⟩
      apply Nat.le_of_mul_le_mul_left _ pos
      linarith only [this,b]
    apply (card_le_card g).trans
    rw [Nat.card_Icc,pow_add]
    have r : 0<R := Nat.two_pow_pos _
    change y+64*R+1-y≤R*2^7;omega
  have k := (card_le_card sub).trans (card_biUnion_le.trans
    (sum_le_card_nsmul _ _ _ (fun q _ => h q)))
  rw [smul_eq_mul] at k
  have r : (nums (2^t)).card≤2^(t+5) := by
    apply (ForestLateList.size _).trans;rw [pow_add];have := Nat.two_pow_pos t;omega
  apply k.trans
  apply (Nat.mul_le_mul_right _ r).trans
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by unfold ForestLateScale.cut last at *;omega)

def good (n z : ℕ) := shell n \ (range (last n+1)).biUnion (hits n z)
theorem avoid {z y} (h : y∈good n z) {x} (v : x∈shell n)
    (e : Around z x (reach n)) {t} (l : t≤last n) :
    ¬Near (2^cut n t) (2^t) x y := by
  obtain ⟨m,d⟩ := mem_sdiff.mp h
  exact fun b => d (mem_biUnion.mpr ⟨t,mem_range.mpr (Nat.lt_succ_of_le l),
    mem_filter.mpr ⟨m,x,v,e,b⟩⟩)

theorem many (n z : ℕ) :
    (shell n).card ≤ (good n z).card+(last n+1)*2^(height n-cut n 0+12) := by
  let V := (range (last n+1)).biUnion (hits n z)
  have h := card_biUnion_le.trans (sum_le_card_nsmul (range (last n+1)) (fun t => (hits n z t).card)
    _ (fun t m => one n z t (Nat.le_of_lt_succ (mem_range.mp m))))
  rw [smul_eq_mul,card_range] at h
  have s : shell n⊆good n z ∪ V := by
    intro x v
    by_cases y : x∈V
    · exact mem_union_right _ y
    exact mem_union_left _ (mem_sdiff.mpr ⟨v,y⟩)
  exact (card_le_card s).trans ((card_union_le ..).trans (Nat.add_le_add_left h _))
#print axioms limit
#print axioms one
#print axioms avoid
#print axioms many
end
end StripNearTest
