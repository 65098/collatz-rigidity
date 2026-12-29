-- Lean 4.30.0-rc2. Exponential post-landing time, simultaneous residual matrix.
import GuardDualFuture
namespace GuardDualLate
open GuardDualTable GuardDualSync GuardDualStrip GuardDualHalf GuardDualShift GuardDualFuture
open ForestGateFamily ForestDualGate ForestCoreMatrix GateTest Classical Finset Filter
open IslandPortDigitAfter GuardPackShape CrossScale
noncomputable section
variable {n : ℕ} {S : Finset ℕ} {D : ℕ → Data n}
def Far (K T : ℕ) (F : Data n) := ∀ j l, F.h l+9≤F.h j → ¬Near K T (F.z j) (F.v l)
theorem trim (g : Ordered S D) {K R : ℕ} (k : 1≤K) (p : 2^height n≤K*R) (T : ℕ) :
    ∃ U⊆S, Ordered U D ∧ (∀ i∈U, Far K T (D i)) ∧
      S.card≤U.card+(n+1)^2*((T+1)^4*(3*R+1)) := by
  let V := fun q : Fin (n+1) × Fin (n+1) => S.filter fun i =>
    (D i).h q.2+9≤(D i).h q.1 ∧ Near K T ((D i).z q.1) ((D i).v q.2)
  have f (q) : (V q).card≤(T+1)^4*(3*R+1) := by
    by_cases e : (V q).Nonempty
    · obtain ⟨i,w⟩ := e
      obtain ⟨u,h,_⟩ := mem_filter.mp w
      apply le_trans _ (GuardDualFuture.count g u h k p T)
      exact card_le_card (fun m v => mem_filter.mpr ⟨(mem_filter.mp v).1,(mem_filter.mp v).2.2⟩)
    simp [not_nonempty_iff_eq_empty.mp e]
  let U := S \ univ.biUnion V
  have t : U⊆S := sdiff_subset
  refine ⟨U,t,⟨⟨⟨fun i v => g.1.1.1 _ (t v),fun i v j w => g.1.1.2.1 _ (t v) _ (t w),
    fun i v j w => g.1.1.2.2 _ (t v) _ (t w)⟩,fun i v j w => g.1.2 _ (t v) _ (t w)⟩,
    fun i v => g.2.1 _ (t v),fun i v j w => g.2.2 _ (t v) _ (t w)⟩,?_,?_⟩
  · intro i v j l h m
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

def charge (n : ℕ) := extraFee n+fee n+1
def K (n : ℕ) := 2^(extra n/2)
def T (n : ℕ) := 2^(extra n/20)
def R (n : ℕ) := 2^(height n-extra n/2)
theorem budget (a : 2^128≤n) :
    ((n+1)^2*((T n+1)^4*(3*R n+1)))*2^(charge n+1) ≤ 2^bits n := by
  have l : 1000000≤n := by omega
  have c : clock ((n+2)^6) ≤ 6*(n+2)+3 := by
    apply (Nat.log2_lt (by positivity : 7*(n+2)^6≠0)).mpr
    rw [pow_add,pow_mul']
    have z := Nat.pow_le_pow_left (Nat.lt_two_pow_self : n+2<2^(n+2)).le 6
    have := Nat.pow_pos (show 0<n+2 by omega) (n:=6)
    omega
  have g : charge n+2*(n+1)+20≤extra n/20 := by
    apply Nat.le_div_iff_mul_le (by decide : 0<20) |>.mpr
    apply Nat.le_div_iff_mul_le (by decide : 0<100) |>.mpr
    have z := Nat.pow_le_pow_left (show n+1≤n+2 by omega) 6
    have d : width n+(6*(n+2)+3)*7+6+((6*(n+2)+3)*8+1)*(n+1)+2*(n+1)+20≤
        (n+1)^6/2000 := by
      rw [Nat.le_div_iff_mul_le (by decide : 0<2000)]
      unfold width base
      have m : ((n+2)^6+(6*(n+2)+3)*7+6+((6*(n+2)+3)*8+1)*(n+1)+2*(n+1)+20)*2000≤
          (n+1)^6*2001 := by
        clear a c z
        obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le l
        ring_nf
        omega
      linarith only [m,Nat.sub_add_cancel z]
    have w : charge n+2*(n+1)+20≤(n+1)^6/2000 := by
      unfold charge extraFee fee
      have := Nat.mul_le_mul_right (n+1) c
      linarith only [d,c,this]
    omega
  have s : extra n/2≤height n := by unfold extra height;omega
  have e : 2*(n+1)+4*(extra n/20+1)+(height n-extra n/2+2)+(charge n+1)≤bits n := by
    unfold bits IslandPortGateNormal.lower;omega
  have y : T n+1≤2^(extra n/20+1) := by unfold T;rw [pow_succ];have := Nat.two_pow_pos (extra n/20);omega
  have b : 3*R n+1≤2^(height n-extra n/2+2) := by
    unfold R;rw [pow_add];have := Nat.two_pow_pos (height n-extra n/2);omega
  apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul
    (Nat.pow_le_pow_left (Nat.lt_two_pow_self : n+1<2^(n+1)).le 2)
    (Nat.mul_le_mul (Nat.pow_le_pow_left y 4) b))).trans
  rw [← pow_mul,← pow_mul,← pow_add,← pow_add,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)
theorem forced (bad : ∃ x,0<x ∧ ¬Converges x) :
    ∃ᶠ n in atTop, ∃ (S : Finset ℕ) (D : ℕ → Data n), Ordered S D ∧
      (∀ i∈S, Far (K n) (T n) (D i)) ∧ 2^bits n < (S.card+1)*2^(charge n+1) := by
  apply ((GuardDualHalf.forced bad).and_eventually (eventually_ge_atTop (2^128))).mono
  rintro n ⟨⟨S,D,g,d,q,h⟩,a⟩
  have p : 2^height n≤K n*R n := by
    rw [K,R,← pow_add,Nat.add_sub_of_le (by unfold extra height;omega : extra n/2≤height n)]
  obtain ⟨U,_,w,f,e⟩ := GuardDualLate.trim (S:=S) (D:=D) ⟨g,d,q⟩ (Nat.two_pow_pos _) p (T n)
  refine ⟨U,D,w,f,?_⟩
  change 2^bits n<(S.card+1)*2^charge n at h
  have v := budget a
  rw [pow_succ 2 (charge n)] at v ⊢
  linarith only [h,v,Nat.mul_le_mul_right (2^charge n) e]
#print axioms forced
end
end GuardDualLate
