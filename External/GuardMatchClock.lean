-- Lean 4.30.0-rc2. A single rounded line tested on distinct integer inputs.
import GuardMatchDepth
namespace GuardMatchClock
open GuardMatchRows GuardMatchLines GuardMatchDepth GuardMatchShared GuardMatchPower
open GuardClockReuse StripLines GateTest Filter Classical
noncomputable section

open GuardMatchHarmonic (points weight)
open StripClock Clock24 CrossScale IslandRestart IslandLadderLog StripClockCost

theorem price {j : ℕ} {r : ℕ × ℕ} {B : Family}
    (f : ∀ i∈idx j r, Fits i.1 i.2)
    (a : strip (idx j r) j B) :
    volume (idx j r) B ≤ 4*weight (points (idx j r) B) := by
  have e : ((idx j r : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)).PairwiseDisjoint
      (fun i => (B i).image Prod.fst) := by
    intro i m k n h
    apply Finset.disjoint_left.mpr
    intro y q t
    obtain ⟨p,s,u⟩ := Finset.mem_image.mp q
    obtain ⟨b,g,v⟩ := Finset.mem_image.mp t
    have b1 := (f i m).2.2
    have b2 := (f k n).2.2
    exact h (GuardMatchDepth.unique m n (by omega) (by omega)
      (GuardMatchLane.used (f i m) (a.1 i m) (B:=B) (y:=y) ⟨_,s,.inl u⟩)
      (GuardMatchLane.used (f k n) (a.1 k n) (B:=B) (y:=y) ⟨_,g,.inl v⟩))
  unfold weight points
  rw [Finset.sum_biUnion e,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i m
  have g := a.1 i m
  have u := f i m
  rw [Finset.sum_image g.1.2.1,Finset.mul_sum]
  unfold relative
  rw [show ((B i).card:ℝ)/2^i.2 = ∑ _x∈B i, (1:ℝ)/2^i.2 by simp [div_eq_mul_inv]]
  apply Finset.sum_le_sum
  intro x b
  have t := GuardMatchLane.used u g (B:=B) (y:=x.1) ⟨x,b,.inl rfl⟩
  have pos : (0:ℝ)<x.1 := by
    have := t.1
    have := Nat.two_pow_pos i.2
    exact_mod_cast (by omega : 0<x.1)
  rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) pos,one_mul]
  have c := t.2
  rw [pow_add,mul_comm] at c
  exact_mod_cast c.le

def At (j : ℕ) (r : ℕ × ℕ) (t : Tag) (a : ℝ) (I J y x z : ℕ) :=
  ∃ i∈idx j r, x<2*2^i.1 ∧ keep i.1 x ∧
    First (depth j r) x I ∧ First (depth j r) (x+1) J ∧
    run x I=y ∧ run (x+1) J=z ∧ I+span (last j)=t.1+J ∧
    a=IslandPortPhase.factor (depth j r) x I J ∧ I≤6*i.1 ∧ J≤6*i.1 ∧
    Line j t a (y,z) ∧ Converges y ∧ ¬Converges z

theorem lift {j : ℕ} {r : ℕ × ℕ} {B : Family} {t : Tag} {a : ℝ}
    (f : ∀ i∈idx j r, Fits i.1 i.2) (l : ∀ i∈idx j r, Labeled i.1 i.2 (B i))
    (g : ∀ i∈idx j r, ∀ p∈B i, Trace j i.1 i.2 p t a ∧ Line j t a p)
    {y : ℕ} (m : y∈points (idx j r) B) :
    ∃ I J x z, Slot (last j) (depth j r) I ∧ At j r t a I J y x z := by
  obtain ⟨i,b,w⟩ := Finset.mem_biUnion.mp m
  obtain ⟨⟨y,z⟩,e,rfl⟩ := Finset.mem_image.mp w
  obtain ⟨⟨u,⟨x,I,J,s,k,L,R,c,d,o,_,eq,_⟩,v,_⟩,ln⟩ := g i b _ e
  obtain ⟨_,_,_,_,_,p,q⟩ := (l i b).1.1 _ e
  obtain ⟨h,_,_,D⟩ := spec b
  have l1 := (f i b).2.1
  have l2 := (f i b).2.2
  have F := c.2.2.1
  have G := d.2.2.1
  have E : i.1-(i.2+step i.1)+step i.1=depth j r := by omega
  simp only [E,Nat.add_zero] at F G
  refine ⟨I,J,x,z,?_,i,b,s,k,F,G,c.2.2.2,d.2.2.2,by omega,by rw [← D];exact eq,L,R,ln,p,q⟩
  have u := place (Nat.mul_pos (by decide : 0<32768) (Nat.succ_pos i.1.log2) : 0<step i.1)
    c.2.1 (fun z => k.2 (.inl z)) (by omega : depth j r+7*step i.1≤ i.1) F
  obtain ⟨b1,e1,e2,e3,e4⟩ := u
  have w := (fixed h).2
  unfold span at w
  exact ⟨b1,e1,e2,by omega,by omega⟩

def Exact (j : ℕ) (r : ℕ × ℕ) (t : Tag) (a : ℝ) (I J A B y : ℕ) :=
  ∃ x z, At j r t a I J y x z ∧ odds x I=A ∧ odds (x+1) J=B

theorem compress {j : ℕ} {r : ℕ × ℕ} {t : Tag} {a : ℝ} (Y : Finset ℕ)
    (v : ∀ y∈Y, ∃ I J x z, Slot (last j) (depth j r) I ∧ At j r t a I J y x z) :
    ∃ Z⊆Y, weight Y ≤ span (last j)*weight Z ∧
      ∃ I J A B, ∀ y∈Z, Exact j r t a I J A B y := by
  obtain ⟨m,w⟩ := window (last j) (depth j r)
  let P := Finset.Ico m (m+span (last j))
  have ne : P.Nonempty := ⟨m,Finset.mem_Ico.mpr ⟨le_rfl,by unfold span;omega⟩⟩
  have u (y : ℕ) : ∃ I, y∈Y → I∈P ∧ ∃ J x z, At j r t a I J y x z := by
    by_cases b : y∈Y
    · obtain ⟨I,J,x,z,q,c⟩ := v y b
      exact ⟨I,fun _ => ⟨Finset.mem_Ico.mpr (w I q),J,x,z,c⟩⟩
    exact ⟨0,fun z => (b z).elim⟩
  choose F g using u
  let part := fun I => Y.filter fun y => F y=I
  obtain ⟨I,_,d⟩ := Finset.exists_max_image P (fun i => weight (part i)) ne
  refine ⟨part I,Finset.filter_subset _ _,?_,?_⟩
  · have l := Finset.sum_le_sum d
    rw [Finset.sum_const,nsmul_eq_mul,show P.card=span (last j) by simp [P]] at l
    apply le_trans _ l
    unfold weight part
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro y b
    rw [Finset.sum_eq_single_of_mem (F y) (g y b).1]
    · simp
    intro k _ n;exact if_neg (Ne.symm n)
  have o (y : ℕ) (b : y∈part I) : ∃ J x z, At j r t a I J y x z := by
    obtain ⟨p,q⟩ := Finset.mem_filter.mp b
    rw [← q];exact (g y p).2
  by_cases p : (part I).Nonempty
  · obtain ⟨y,b⟩ := p
    obtain ⟨J,x,z,_,_,_,_,f,q,_,_,e,_⟩ := o y b
    refine ⟨I,J,odds x I,odds (x+1) J,fun y b => ?_⟩
    obtain ⟨L,X,Z,r⟩ := o y b
    have eq : L=J := by obtain ⟨_,_,_,_,_,_,_,_,u,_⟩ := r;omega
    subst L
    refine ⟨X,Z,r,?_⟩
    obtain ⟨_,_,_,_,w,v,_⟩ := r
    exact ⟨JointClock.unique w f,JointClock.unique v q⟩
  exact ⟨0,0,0,0,fun y g => (p ⟨y,g⟩).elim⟩

def factor (j : ℕ) : ℝ := 48*W j*(lossFactor (last j):ℝ)*span (last j)

theorem forced (bad : ∃ x, 0<x ∧ ¬Converges x) (b : ℕ → ℝ) (s : Summable b) :
    ∃ᶠ j in atTop, ∃ r∈pool, ∃ t∈palette (last j), ∃ a : ℝ, 1/2≤a ∧ a≤2 ∧
      ∃ I J A B, ∃ Y : Finset ℕ, (∀ y∈Y, Exact j r t a I J A B y) ∧
        b j < factor j*weight Y := by
  apply (GuardMatchDepth.forced bad b s).mono
  rintro j ⟨r,m,B,u,f,o⟩
  have q := price f u
  obtain ⟨l,t,v,a,p,w,g⟩ := u
  obtain ⟨Z,_,e,I,J,A,D,z⟩ := compress (points (idx j r) B) (fun _ y => lift f l g y)
  refine ⟨r,m,t,v,a,p,w,I,J,A,D,Z,z,o.trans_le ?_⟩
  apply (mul_le_mul_of_nonneg_left (q.trans (mul_le_mul_of_nonneg_left e
    (by norm_num : (0:ℝ)≤4))) (by positivity : (0:ℝ)≤12*W j*(lossFactor (last j):ℝ))).trans
  unfold factor;exact le_of_eq (by ring)

#print axioms lift
#print axioms compress
#print axioms forced
end
end GuardMatchClock
