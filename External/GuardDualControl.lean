-- Lean 4.30.0-rc2. A real matrix admitting simultaneous long even lifts.
import GuardDualCross
namespace GuardDualControl
open GuardDualTable GuardDualShift GuardDualCross GuardDualLate GuardDualDistance GuardDualFuture
open GateTest Finset Classical Filter FloorVisits ForestGateFamily ForestDualGate IslandPortGateDest
noncomputable section
variable {n : ℕ} {S : Finset ℕ} {D : ℕ → Data n}
theorem count (g : Ordered S D) {i} (w : i∈S) {j l : Fin (n+1)}
    (d : (D i).h l+9≤(D i).h j) (r : ℕ) :
    (S.filter fun x => ¬Clear r ((D x).z j) ((D x).v l)).card ≤ 3*(r+1) := by
  let F := fun a b : ℕ => S.filter fun x =>
    shift j l a b (D x)∈Icc (-(r:ℤ)) (-(r:ℤ)+(2*r:ℕ))
  have h (a b : ℕ) (v : 0<b) (t : 48*a≤b*2^9) : (F a b).card≤r+1 := by
    apply (interval g w d t v (-(r:ℤ)) (2*r)).trans
    apply Nat.add_le_add_right
    apply Nat.div_le_of_le_mul
    linarith only [Nat.mul_le_mul_left r v,Nat.zero_le r]
  have c : (S.filter fun x => ¬Clear r ((D x).z j) ((D x).v l))⊆
      F 1 1 ∪ F 2 1 ∪ F 1 2 := by
    intro x u
    obtain ⟨y,z⟩ := mem_filter.mp u
    simp only [F,mem_union,mem_filter,y,true_and,mem_Icc,shift]
    unfold Clear Away at z
    omega
  apply (card_le_card c).trans
  apply (card_union_le ..).trans
  have p := card_union_le (F 1 1) (F 2 1)
  have := h 1 1 (by decide) (by decide)
  have := h 2 1 (by decide) (by decide)
  have := h 1 2 (by decide) (by decide)
  omega
def Free (r : ℕ) (F : Data n) := ∀ j l,F.h l+9≤F.h j → Clear r (F.z j) (F.v l)
theorem trim (g : Ordered S D) (r : ℕ) :
    ∃ U⊆S, Ordered U D ∧ (∀ i∈U, Free r (D i)) ∧
      S.card≤U.card+(n+1)^2*(3*(r+1)) := by
  let V := fun q : Fin (n+1) × Fin (n+1) => S.filter fun i =>
    (D i).h q.2+9≤(D i).h q.1 ∧ ¬Clear r ((D i).z q.1) ((D i).v q.2)
  have f (q) : (V q).card≤3*(r+1) := by
    by_cases e : (V q).Nonempty
    · obtain ⟨i,w⟩ := e
      obtain ⟨u,h,_⟩ := mem_filter.mp w
      apply le_trans _ (GuardDualControl.count g u h r)
      exact card_le_card (fun m v => mem_filter.mpr ⟨(mem_filter.mp v).1,(mem_filter.mp v).2.2⟩)
    simp [not_nonempty_iff_eq_empty.mp e]
  let U := S \ univ.biUnion V
  have t : U⊆S := sdiff_subset
  refine ⟨U,t,⟨⟨⟨fun i v => g.1.1.1 _ (t v),fun i v j w => g.1.1.2.1 _ (t v) _ (t w),
    fun i v j w => g.1.1.2.2 _ (t v) _ (t w)⟩,fun i v j w => g.1.2 _ (t v) _ (t w)⟩,
    fun i v => g.2.1 _ (t v),fun i v j w => g.2.2 _ (t v) _ (t w)⟩,?_,?_⟩
  · intro i v j l h
    by_contra m
    exact (mem_sdiff.mp v).2 (mem_biUnion.mpr ⟨(j,l),mem_univ _,mem_filter.mpr ⟨t v,h,m⟩⟩)
  have sub : S⊆U∪univ.biUnion V := by
    intro i v
    by_cases e : i∈univ.biUnion V
    · exact mem_union_right _ e
    exact mem_union_left _ (mem_sdiff.mpr ⟨v,e⟩)
  apply ((card_le_card sub).trans (card_union_le ..)).trans
  apply Nat.add_le_add_left
  have z := card_biUnion_le (s:=univ) (t:=V)
  apply z.trans
  have y := sum_le_card_nsmul univ (fun q => (V q).card) _ (fun q _ => f q)
  simpa only [smul_eq_mul,card_univ,Fintype.card_prod,Fintype.card_fin,pow_two] using y

theorem lift {F : Data n} (_a : 2^128≤n) (d : Ok F) (e : Free (R n) F) {j l}
    (h : F.h l+9≤F.h j) : Crossing (2^height n) (R n) (F.z j) (F.v l) := by
  have hi (k) : 2^height n<X F k := by
    obtain ⟨f,b,_⟩ := d.2 k
    have z := (mem_filter.mp (StripGateDual.edgeOf (mem_filter.mp b).1)).2.1
    exact (Nat.pow_lt_pow_right (by decide : 1<2) (show height n<F.h k by
      have := f.1;unfold height;omega)).trans_le z
  have side {x y m} (p : Landing (2^height n) x y m) (v : 2^height n<x) : 2^height n<2*y := by
    apply highSide p
    cases m with
    | zero => have z : x=y := p.1;have := p.2.1;omega
    | succ m => omega
  obtain ⟨_,_,p,_,_,_,b,_⟩ := d.2 j
  obtain ⟨_,_,_,q,_,_,_,c⟩ := d.2 l
  exact cross (e j l h) (side p (hi j)) (side q ((hi l).trans (Nat.lt_succ_self _)))
    p.2.1 q.2.1 b c
theorem forced (bad : ∃ x,0<x ∧ ¬Converges x) :
    ∃ᶠ n in atTop, ∃ (S : Finset ℕ) (D : ℕ → Data n), Ordered S D ∧
      (∀ i∈S, Far (K n) (T n) (D i) ∧ Separated (D i) ∧
        ∀ j l,(D i).h l+9≤(D i).h j → Crossing (2^height n) (R n) ((D i).z j) ((D i).v l)) ∧
      2^bits n < (S.card+1)*2^(charge n+2) := by
  apply ((GuardDualDistance.forced bad).and_eventually (eventually_ge_atTop (2^128))).mono
  rintro n ⟨⟨S,D,g,d,q⟩,a⟩
  obtain ⟨U,t,v,w,b⟩ := GuardDualControl.trim g (R n)
  refine ⟨U,D,v,fun i u => ⟨(d i (t u)).1,(d i (t u)).2,fun j l =>
    lift a (v.1.1.1 i u) (w i u)⟩,?_⟩
  have k : 16≤(T n+1)^4 := Nat.pow_le_pow_left (show 2≤T n+1 by
    have : 0<T n := Nat.two_pow_pos _;omega) 4
  have y : 3*(R n+1)*2≤(T n+1)^4*(3*R n+1) := by
    have := Nat.mul_le_mul_right (3*R n+1) k
    omega
  have z := (Nat.mul_le_mul_right (2^(charge n+1)) (Nat.mul_le_mul_left ((n+1)^2) y)).trans (budget a)
  rw [show charge n+2=charge n+1+1 by omega,pow_succ 2 (charge n+1)]
  linarith only [z,q,Nat.mul_le_mul_right (2^(charge n+1)) b]
#print axioms forced
end
end GuardDualControl
