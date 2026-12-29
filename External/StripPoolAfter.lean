-- Lean 4.30.0-rc2. One extra forbidden centre per possible 3-adic exponent difference, up to a factor of seven.
import StripPoolPacking
namespace StripPoolAfter
open GuardDualFuture ForestGateFamily ForestLateList StripNearTest StripFuzzySpan StripPreSpan
open StripPoolCharge StripPoolSample Finset Classical CrossScale Clock24
noncomputable section
variable {n x y z : ℕ}
def horizon (n : ℕ) := 2^speed n
def rad (n : ℕ) := 2^(g n-10)
def prec (n : ℕ) := 2^(height n-(g n-10))
def normal (n y c : ℕ) :=
  max (2^(height n-1)+1) (min (2^height n) (c*y/den (horizon n)))
def extra (n : ℕ) (U : Finset ℕ) :=
  U ∪ U.biUnion fun y => (nums (horizon n)).image (normal n y)
def factor (n : ℕ) := 2^(speed n+5)
def Strong (n x y : ℕ) := Apart n x y ∧ ¬Near (prec n) (horizon n) x y

theorem quotient {x y : ℕ} (s : x∈shell n) (v : y∈shell n) 
    (b : Near (prec n) (horizon n) x y) :
    let B := den (horizon n)
    let R := rad n
    ∃ c∈nums (horizon n),c≤8*B ∧ c*x≤B*y+24*B*R ∧ B*y≤c*x+24*B*R := by
  intro B R
  have p : 2^height n≤prec n*R := by
    unfold R rad prec;rw [← pow_add];exact Nat.pow_le_pow_right (by decide) (by omega)
  have high {w} (a : w∈shell n) : 2^height n<2*w := by
    have l := (mem_Ioc.mp a).1
    apply lt_of_le_of_lt _ (Nat.mul_lt_mul_of_pos_left l (by decide : 0<2))
    rw [← pow_succ'];exact Nat.pow_le_pow_right (by decide) (by omega)
  have k : 1≤prec n := Nat.two_pow_pos _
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


theorem cover (a : 10000≤height n) (s : x∈shell n) (v : y∈shell n)
    (b : Near (prec n) (horizon n) x y) :
    ∃ c∈nums (horizon n),normal n x c∈shell n ∧ Around (normal n x c) y (tol n-1) := by
  obtain ⟨c,t,_,p,q⟩ := quotient s v b
  let B := den (horizon n)
  let R := rad n
  change c*x≤B*y+24*B*R at p
  change B*y≤c*x+24*B*R at q
  have l : 0<B := by unfold B den A;positivity
  have r : 24*R≤tol n-1 := by
    have e : tol n=R*128 := by
      unfold tol R rad
      rw [show 128=2^7 by decide,← pow_add];congr 1;unfold g;omega
    have f : 0<R := Nat.two_pow_pos _
    omega
  have h1 : c*x/B≤y+24*R := Nat.div_le_of_le_mul (by linarith only [p])
  have h2 : y≤c*x/B+24*R := by
    have u := (Nat.div_lt_iff_lt_mul l).mp (Nat.lt_succ_self (c*x/B))
    apply Nat.le_of_lt_succ
    apply Nat.lt_of_mul_lt_mul_left (a:=B)
    linarith only [u,q]
  obtain ⟨p0,q0⟩ := mem_Ioc.mp v
  refine ⟨c,t,mem_Ioc.mpr ?_,?_⟩ <;> unfold normal
  · constructor <;> omega
  unfold B at h1 h2
  unfold Around;omega

theorem size (n : ℕ) (U : Finset ℕ) : (extra n U).card ≤ U.card*factor n := by
  apply (card_union_le ..).trans
  have p := ForestLateList.size (horizon n)
  have m : (U.biUnion fun y => (nums (horizon n)).image (normal n y)).card ≤
      U.card*((2*horizon n+1)*7) := by
    apply card_biUnion_le.trans
    simpa only [smul_eq_mul] using (sum_le_card_nsmul U
      (fun y => ((nums (horizon n)).image (normal n y)).card) _ (fun y _ => card_image_le.trans p))
  apply (Nat.add_le_add_left m _).trans
  rw [show U.card+U.card*((2*horizon n+1)*7)=
    U.card*(1+(2*horizon n+1)*7) by ring]
  apply Nat.mul_le_mul_left
  unfold factor horizon;rw [pow_add];have := Nat.two_pow_pos (speed n);omega

theorem lift (a : 10000≤height n) (U : Finset ℕ) (t : x∈U) (s : x∈shell n) (v : y∈shell n)
    (p : ∀ z∈extra n U,z∈shell n → Apart n z y) : Strong n x y := by
  refine ⟨p _ (mem_union_left _ t) s,?_⟩
  intro b
  obtain ⟨c,u,g,f⟩ := cover a s v b
  exact p _ (mem_union_right _ (mem_biUnion.mpr ⟨x,t,mem_image_of_mem _ u⟩)) g f
theorem symm (b : Strong n x y) : Strong n y x := by
  refine ⟨fun p => b.1 ⟨p.2,p.1⟩,?_⟩
  rintro ⟨i,t,j,u,g,h,f,d⟩
  exact b.2 ⟨j,u,i,t,h,g,d,f⟩
#print axioms quotient
#print axioms cover
#print axioms size
#print axioms lift
end
end StripPoolAfter
