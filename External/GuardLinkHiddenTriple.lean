-- Lean 4.30.0-rc2. One order of the increments works on every column of three Hidden tables.
import GuardLinkTripleThin
import ForestHiddenBlock
namespace GuardLinkHiddenTriple
open GuardLinkWordBand GuardLinkPoolPhase GuardLinkWordTight ForestGateFamily ForestPoolPairs
open IslandPortRatioPoolWord IslandPortRatioPoolMatch IslandPortRatioPalette IslandPortRatioRelay
open GuardDualTable GuardDualSlope Finset Classical Filter GateTest ForestHiddenBlock
open StripPoolAfter StripPoolSample StripPoolPolicy StripPoolDense StripPoolBlind IslandPortRatioOrdered
noncomputable section
variable {n : ℕ}
def lineX (f : ℕ → Sample n) (u : ℕ → ℕ → ℕ) (i e : ℕ) : ℤ :=
  baseX (F f i) (u e i)
def lineR (f : ℕ → Sample n) (u : ℕ → ℕ → ℕ) (j : Col n) (b : Bool) (i e : ℕ) : ℤ :=
  rem0 (F f i) j b (u e i)
def triple (pol : Policy n) :=
  ∃ f : ℕ → Sample n, Ordered (count n) (Done pol) f ∧
    ∃ E⊆range (count n), ∃ x y z, E={x,y,z} ∧ x≠y ∧ x≠z ∧ y≠z ∧
    (∀ i∈E,real (F f i)) ∧ (∀ i∈E,∀ l∈E,key (F f i)=key (F f l)) ∧
    ∃ W : Finset ℕ, 2^(height n/16)<W.card ∧ ∃ u : ℕ → ℕ → ℕ,
    (∀ e∈W,Hidden f e E ∧ ∀ i∈E,u e i∈rows (F f i) ∧ word (atRow (F f i) (u e i))=e ∧
      (pivot (f i).1,u e i)∉(f i).2 ∧ ∀ j b,∀ v∈lot (f i),Strong n v (out (atRow (F f i) (u e i)) j b)) ∧
    ∀ e∈W,∀ g∈W,e<g → GuardLinkSix.sorted (lineX f u) x y z e g ∧
    ∀ j b, GuardLinkSix.sorted (lineR f u j b) x y z e g ∧
      let d := fun i => lineR f u j b i g-lineR f u j b i e
      (2:ℤ)^(height n/5)*(d z-d x)<m (F f z) j b
theorem select (a0 : 2^128≤n) {pol : Policy n} (h : Blocks pol) : triple pol := by
  obtain ⟨f,o,t⟩ := h
  obtain ⟨E,B,c,p,k,S,v,H⟩ := t 3 (by decide)
  have pick (e) (q : e∈S) := H e q
  unfold Hidden at pick
  choose! u U T using pick
  have h0 : 1000≤height n := by
    have := Nat.pow_le_pow_left (show 5000≤n+1 by omega) 6
    unfold height;omega
  have L : height n/5+1≤cut n := by unfold cut height at *;omega
  have room : 2^(2*(height n/5+2))*(2^(height n/16))^6<S.card := by
    rw [←pow_mul,←pow_add]
    exact (Nat.pow_le_pow_right (by decide) (by omega)).trans_lt v
  have A (x) (X : x∈E) (y) (Y : y∈E) (i) (I : i∈S) :
      |lineX f u x i-lineX f u y i|<(2:ℤ)^cut n :=
    window ((U i I x X).2.1.trans (U i I y Y).2.1.symm)
  obtain ⟨W,s,w,x,y,z,G,X,Y,Z,P⟩ := GuardLinkTripleThin.three c _ A L room
  refine ⟨f,o,E,B,x,y,z,G,X,Y,Z,p,k,W,w,u,fun e q => ⟨H e (s q),U e (s q)⟩,?_⟩
  intro e q g r l
  obtain ⟨R,D⟩ := P e q g r l
  refine ⟨R,?_⟩
  intro j b
  let dx := fun i => lineX f u i g-lineX f u i e
  let dr := fun i => lineR f u j b i g-lineR f u j b i e
  have eq (i) (I : i∈E) (v) (V : v∈E) :
      dr i-dr v=(a (F f i) j b:ℤ)*(dx i-dx v) := by
    have h := line (p i I) (p v V) (k i I v V)
      (U g (s r) i I).1 (U e (s q) i I).1 (U g (s r) v V).1 (U e (s q) v V).1
      (j:=j) (b:=b) (T g (s r) i I v V j b) (T e (s q) i I v V j b)
    unfold err delta at h
    unfold dr dx lineR lineX
    linarith only [h]
  have X0 : x∈E := by rw [G];simp
  have Y0 : y∈E := by rw [G];simp
  have Z0 : z∈E := by rw [G];simp
  have pos (i) : 0<(a (F f i) j b:ℤ) := by unfold a mult;split <;> positivity
  have le (i) (I : i∈E) (v) (V : v∈E) (h : dx i≤dx v) : dr i≤dr v :=
    sub_nonpos.mp ((eq i I v V).le.trans (mul_nonpos_of_nonneg_of_nonpos (pos i).le (sub_nonpos.mpr h)))
  refine ⟨⟨le x X0 y Y0 R.1,le y Y0 z Z0 R.2⟩,?_⟩
  change (2:ℤ)^(height n/5)*(dr z-dr x)<_
  rw [eq z Z0 x X0,mul_left_comm]
  exact (mul_lt_mul_of_pos_left D (pos z)).trans_le (slope a0 (p z Z0) j b)
theorem forced (bad : ∃ x,0<x ∧ ¬Converges x) :
    ∃ᶠ n in atTop, Can (n:=n) (fun _ _ => True) ∧ ∀ pol : Policy n, Can pol → triple pol := by
  apply ((ForestHiddenBlock.forced bad).and_eventually (eventually_ge_atTop (2^128))).mono
  rintro n ⟨⟨v,h⟩,a⟩
  exact ⟨v,fun p g => select a (h p g)⟩
#print axioms forced
end
end GuardLinkHiddenTriple
