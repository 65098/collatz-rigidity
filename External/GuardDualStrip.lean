-- Lean 4.30.0-rc2. One row parameter for all columns and both colors.
import GuardDualLine
namespace GuardDualStrip
open GuardDualTable GuardDualSync GuardDualLine ForestGateFamily ForestDualGate
open GateTest Finset Classical Filter IslandPortDigitAfter GuardPackShape
open FloorVisits Clock24
noncomputable section
variable {n : ℕ}
def rem (x z m o : ℕ) := z-3^o*x/2^m
theorem diff {x z m o b : ℕ} (h : Landing (2^b) x z m) (g : odds x m=o) :
    z=3^o*x/2^m+rem x z m o ∧ rem x z m o≤o := by
  obtain ⟨a,c⟩ := GuardPackSpace.line h g
  have l := Nat.div_le_of_le_mul a
  have u : z≤3^o*x/2^m+o := by
    have e := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos m)).mp (Nat.lt_succ_self (3^o*x/2^m))
    by_contra! t
    have v := Nat.mul_le_mul_left (2^m) t
    rw [Nat.mul_succ,mul_add] at v
    rw [Nat.succ_mul] at e
    linarith only [e,c,v]
  unfold rem;omega
def L (D : Data n) (j : Fin (n+1)) := rem (X D j) (D.z j) (D.m j) (o D j)
def R (D : Data n) (j : Fin (n+1)) := rem (X D j+1) (D.v j) (D.t j) (p D j)
def low (D : Data n) := D.y%2^base n
def hi (D : Data n) := prefixAt D.y ((n+2)^6)/2^base n
def add (D : Data n) (j : Fin (n+1)) := 2^base n*(hi D%2^(D.h j+1-base n))
theorem split {D : Data n} (d : Ok D) (j : Fin (n+1)) : X D j=low D+add D j := by
  let v := prefixAt D.y ((n+2)^6)
  obtain ⟨l,u⟩ := (d.2 j).1
  have a : base n≤D.h j+1 := by unfold base;omega
  have f : v%2^base n=low D := Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega))
  have g : v%2^(D.h j+1)=X D j := Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega))
  rw [← g,← f,add,show 2^(D.h j+1)=2^base n*2^(D.h j+1-base n) by
    rw [← pow_add,Nat.add_sub_of_le a],Nat.mod_mul]
  rfl
def fixed (D F : Data n) := hi D=hi F ∧ ∀ j,L D j=L F j ∧ R D j=R F j ∧ delta D j=delta F j
abbrev Key (n : ℕ) := Fin (2^(width n+1)) ×
    (Fin (n+1) → Fin (M n) × Fin (M n) × Fin (bound n))
def record (D : Data n) : Key n :=
  let f := fun v => (⟨v%M n,Nat.mod_lt _ (by unfold M;omega)⟩ : Fin (M n))
  (⟨hi D,by
    rw [hi,Nat.div_lt_iff_lt_mul (by positivity),← pow_add]
    exact (Nat.mod_lt _ (Nat.two_pow_pos _)).trans_le
      (Nat.pow_le_pow_right (by decide) (by unfold width;omega))⟩,
    fun j => (f (L D j),f (R D j),⟨_,Nat.mod_lt (delta D j) (by unfold bound M;positivity)⟩))
theorem decode {D F : Data n} (d : Ok D) (f : Ok F) (e : record D=record F) : fixed D F := by
  refine ⟨congrArg (fun x => x.1.val) e,?_⟩
  intro j
  let v := fun x : Key n => ((x.2 j).1.val,(x.2 j).2.1.val,(x.2 j).2.2.val)
  have get (D : Data n) (d : Ok D) : v (record D)=(L D j,R D j,delta D j) := by
    obtain ⟨⟨_,h⟩,_,a,b,i,t,_⟩ := d.2 j
    have u := (diff a rfl).2.trans ((ForestGateFiber.oddCount _ _).trans i)
    have w := (diff b rfl).2.trans ((ForestGateFiber.oddCount _ _).trans t)
    change L D j≤_ at u
    change R D j≤_ at w
    exact Prod.ext (Nat.mod_eq_of_lt (show L D j<M n by unfold M;omega)) (Prod.ext
      (Nat.mod_eq_of_lt (show R D j<M n by unfold M;omega)) (Nat.mod_eq_of_lt (label d j).2))
  have g := get D d
  rw [e,get F f] at g
  simpa only [Prod.mk.injEq] using g.symm
def extraFee (n : ℕ) := width n+1+(3*clock ((n+2)^6)+1)*(n+1)
theorem price (n : ℕ) : Fintype.card (Key n)≤2^extraFee n := by
  let c := clock ((n+2)^6)
  have m : M n≤2^c := by
    have t : 7*(n+2)^6 < 2^c := Nat.lt_log2_self
    unfold M;omega
  have k : M n*(M n*bound n)≤2^(3*c+1) := by
    apply (Nat.mul_le_mul m (Nat.mul_le_mul m (Nat.mul_le_mul_left 2 m))).trans
    rw [pow_succ,mul_comm 2 (2^c),← mul_assoc,← mul_assoc,← pow_add,← pow_add]
    exact le_of_eq (by rw [show c+c+c=3*c by omega])
  simp only [Key,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,extraFee]
  rw [pow_add (2:ℕ) (width n+1),pow_mul]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left k _)
def Grid (S : Finset ℕ) (D : ℕ → Data n) := Matrix S D ∧ ∀ i∈S,∀ k∈S,fixed (D i) (D k)
theorem trim {S : Finset ℕ} {D : ℕ → Data n} (g : Matrix S D) :
    ∃ U,Grid U D ∧ S.card≤U.card*2^extraFee n := by
  let V := fun c => S.filter (fun i => record (D i)=c)
  letI : Nonempty (Fin (M n)) := ⟨⟨0,by unfold M;omega⟩⟩
  letI : Nonempty (Fin (bound n)) := ⟨⟨0,by unfold bound M;positivity⟩⟩
  obtain ⟨c,_,b⟩ := exists_max_image univ (fun r => (V r).card) univ_nonempty
  have u {i} (v : i∈V c) := (mem_filter.mp v).1
  refine ⟨V c,⟨⟨fun i v => g.1 i (u v),fun i v k w => g.2.1 i (u v) k (u w),
    fun i v k w => g.2.2 i (u v) k (u w)⟩,fun i v k w => GuardDualStrip.decode
    (g.1 _ (u v)) (g.1 _ (u w)) ((mem_filter.mp v).2.trans (mem_filter.mp w).2.symm)⟩,?_⟩
  have sub : S ⊆ univ.biUnion V := fun i v => mem_biUnion.mpr ⟨_,mem_univ _,mem_filter.mpr ⟨v,rfl⟩⟩
  have z := (card_le_card sub).trans (card_biUnion_le.trans (sum_le_card_nsmul _ _ _ b))
  rw [card_univ,smul_eq_mul,mul_comm] at z
  exact z.trans (Nat.mul_le_mul_left _ (price n))
theorem forced (bad : ∃ x,0<x ∧ ¬Converges x) :
    ∃ᶠ n in atTop, ∃ (S : Finset ℕ) (D : ℕ → Data n), Grid S D ∧
      2^bits n < (S.card+1)*2^(extraFee n+fee n) := by
  apply (GuardDualSync.forced bad).mono
  rintro n ⟨S,D,h,v⟩
  obtain ⟨U,g,t⟩ := trim h
  refine ⟨U,D,g,v.trans_le ?_⟩
  rw [pow_add,← mul_assoc,add_mul U.card,one_mul]
  exact Nat.mul_le_mul_right _ (Nat.add_le_add t (Nat.two_pow_pos _))
#print axioms forced
end
end GuardDualStrip
