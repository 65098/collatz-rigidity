-- Lean 4.30.0-rc2. One canonical dyadic projection per state, keeping both arms up to first landing.
import StripPoolFork
import ForestPoolPack
namespace StripPoolTrace
open ForestGateFamily StripNearTest StripFuzzySpan StripPreSpan StripPreEdge GuardDualTable
open FloorVisits CrossScale Finset Classical
noncomputable section
variable {n x d r : ℕ} {U : Finset ℕ} {F : Data n}

def snap (n x : ℕ) : ℕ :=
  if _ : 2^height n < x then snap n (x/2) else max (2^(height n-1)+1) x
termination_by x
decreasing_by have := Nat.two_pow_pos (height n);omega
theorem scale (x n : ℕ) (p : 2^(height n-1)<x) (k : ℕ) :
    snap n (2^k*x) = snap n x := by
  induction k with
  | zero => simp
  | succ k ih =>
    have b : 2^height n≤2^(height n-1+1) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_succ] at b
    have e := Nat.le_mul_of_pos_left x (Nat.two_pow_pos k)
    rw [pow_succ',mul_assoc,snap, dif_pos (by omega),Nat.mul_div_cancel_left _ (by decide)]
    exact ih

theorem normal (a : 0<height n) (p : 2^(height n-1)≤x) :
    snap n x∈shell n ∧ ∃ j : ℕ, Around (snap n x) (x/2^j) 1 := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    have t : 2^height n=2^(height n-1)*2 := by
      rw [← pow_succ,Nat.sub_add_cancel a]
    have := Nat.two_pow_pos (height n-1)
    rw [snap];split
    next b =>
      obtain ⟨m,j,u⟩ := ih (x/2) (by omega) (by omega)
      refine ⟨m,j+1,?_⟩
      rw [pow_succ',← Nat.div_div_eq_div_mul];exact u
    next b =>
      refine ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,0,?_⟩
      simp only [pow_zero,Nat.div_one,Around];omega

def slots (n : ℕ) := (univ : Finset (Fin (n+1))) ×ˢ (range 2 ×ˢ range (M n+1))
def trace (F : Data n) :=
  ((slots n).filter fun s => Before n (X F s.1+s.2.1) s.2.2).image
    fun s => snap n (run (X F s.1+s.2.1) s.2.2)
def fee (n : ℕ) := (n+1)*(2*(M n+1))
theorem bound (F : Data n) : (trace F).card ≤ fee n := by
  apply card_image_le.trans
  apply (card_filter_le ..).trans
  simp [slots,fee]
theorem stay (a : 2^128≤n) (o : Ok F) (j) (e : r≤1) (b : Before n (X F j+r) d) :
    d≤M n ∧ 2^(height n-1)<run (X F j+r) d := by
  obtain ⟨p,q,l,t,h,k,_⟩ := o.2 j
  have w := (size a p).1
  have m := p.1
  have f := p.2
  have v : height n<F.h j := by unfold height;omega
  have s := (mem_filter.mp (StripGateDual.edgeOf (mem_filter.mp q).1)).2.1
  have lo := (Nat.pow_lt_pow_right (by decide : 1<2) v).trans_le s
  have arm {y u} (g : Landing (2^height n) (X F j+r) y u) (h : u≤6*F.h j) :
      d≤M n ∧ 2^(height n-1)<run (X F j+r) d := by
    have du : d≤u := le_of_not_gt fun z => (b u z).not_ge (g.1.trans_le g.2.1)
    refine ⟨by unfold M;omega,?_⟩
    rcases du.eq_or_lt with rfl|i
    · have ht : 0<d := by
        by_contra! t0
        have h0 := g.1.trans_le g.2.1
        rw [Nat.eq_zero_of_le_zero t0,run] at h0
        omega
      have high := IslandPortGateDest.highSide g ht
      rw [show height n=height n-1+1 by omega,pow_succ] at high
      rw [g.1];omega
    exact lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (Nat.sub_le ..)) (g.2.2 d i)
  rcases Nat.eq_zero_or_pos r with u|u
  · subst r; exact arm l h
  rw [show r=1 by omega] at b arm ⊢
  exact arm t k

theorem member (a : 2^128≤n) (o : Ok F) (j) (e : r≤1) (b : Before n (X F j+r) d) :
    snap n (run (X F j+r) d) ∈ trace F := by
  have z := (stay a o j e b).1
  exact mem_image.mpr ⟨(j,r,d),mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _,mem_product.mpr
    ⟨mem_range.mpr (Nat.lt_succ_of_le e),mem_range.mpr (Nat.lt_succ_of_le z)⟩⟩,b⟩,rfl⟩

theorem far (a : 2^128≤n) (o : Ok F) (p : StripPoolEdge.Clean U F)
    (u : U.card≤StripPoolCharge.room n) {y z} (c : y∈U) (s : y∈shell n) (v : z∈trace F) :
    z∈shell n ∧ ¬Around y z (tol n-1) := by
  obtain ⟨⟨j,r,d⟩,h,rfl⟩ := mem_image.mp v
  obtain ⟨m,b⟩ := mem_filter.mp h
  have e : r≤1 := Nat.le_of_lt_succ (mem_range.mp (mem_product.mp (mem_product.mp m).2).1)
  have k := (size a (o.2 j).1).1
  obtain ⟨w,i,q⟩ := normal (by omega : 0<height n) (stay a o j e b).2.le
  refine ⟨w,?_⟩
  intro near
  apply (p j r e).2
  refine ⟨y,?_,d,i,b,?_⟩
  · rw [StripPoolSeries.list,if_pos u];exact mem_inter.mpr ⟨c,s⟩
  change Around y (snap n (run (X F j+r) d)) (tol n-1) at near
  change Around (snap n (run (X F j+r) d)) (run (X F j+r) d/2^i) 1 at q
  unfold Around at *
  have t : 0<tol n := Nat.two_pow_pos _
  omega
#print axioms scale
#print axioms normal
#print axioms stay
#print axioms member
#print axioms far
end
end StripPoolTrace
