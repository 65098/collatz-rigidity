-- Lean 4.30.0-rc2. Adjacent ordinary comparison with genuine odd gap one.
import IslandPortRatioBest
import IslandPortGateSecond
namespace IslandPortRatioOrd
open GateTest FloorVisits CrossScale Clock24 StripGatePixel IslandPortRatioMarks
open IslandPortGateSecond ForestGateFamily Finset Classical Filter
noncomputable section
def V (B z : ℕ) := if 3*z+1≤2*B then (3*z+1)/2 else (3*z+1)/4
def J (B z : ℕ) := if 3*z+1≤2*B then 3 else 4
def A (B z : ℕ) := B<2*z ∧ z<B ∧ z%4=1 ∧ Converges z
theorem inj (B : ℕ) : Set.InjOn (V B) {z | A B z} := by
  rintro z ⟨_,_,l,_⟩ y ⟨_,_,r,_⟩ e
  unfold V at e
  split at e <;> split at e <;> omega

theorem real {B z : ℕ} (a : A B z) :
    Landing B (4*z) z 2 ∧ odds (4*z) 2=0 ∧
    Landing B (4*z+1) (V B z) (J B z) ∧ odds (4*z+1) (J B z)=1 ∧
    Converges (V B z) ∧ B<2*V B z ∧ V B z≤B ∧ z≠V B z := by
  obtain ⟨l,u,r,c⟩ := a
  have t : run z 1=(3*z+1)/2 := by rw [run,run];unfold T;split <;> omega
  have m : run z 2=(3*z+1)/4 := by rw [run,t];unfold T;split <;> omega
  have d : run (4*z+1) 1=6*z+2 := by rw [run,run];unfold T;split <;> omega
  have e : run (4*z+1) 2=3*z+1 := by rw [run,d];unfold T;split <;> omega
  have f : run (4*z+1) 3=(3*z+1)/2 := by rw [run,e];unfold T;split <;> omega
  have g : run (4*z+1) 4=(3*z+1)/4 := by rw [run,f];unfold T;split <;> omega
  have v : run (4*z) 1=2*z := by rw [run,run];unfold T;split <;> omega
  have w : run (4*z) 2=z := by rw [run,v];unfold T;split <;> omega
  have c1 := (WordCover.reach z 1).mp c
  have c2 := (WordCover.reach z 2).mp c
  rw [t] at c1
  rw [m] at c2
  refine ⟨⟨w,u.le,?_⟩,IslandPortDigitExclusion.half z 2 |>.2,?_⟩
  · intro i b
    interval_cases i
    · rw [run];omega
    rw [v];omega
  have o : odds (4*z+1) 3=1 := by rw [odds,e,odds,d,odds,odds,run];omega
  have p : odds (4*z+1) 4=1 := by rw [odds,f,o];omega
  unfold V J
  split
  · refine ⟨⟨f,by omega,?_⟩,o,c1,by omega,by omega,by omega⟩
    intro i h
    interval_cases i
    · rw [run];omega
    · rw [d];omega
    rw [e];omega
  refine ⟨⟨g,by omega,?_⟩,p,c2,by omega,by omega,by omega⟩
  intro i h
  interval_cases i
  · rw [run];omega
  · rw [d];omega
  · rw [e];omega
  rw [f];omega

theorem near {B z : ℕ} (a : A B z) (h w : ℕ) :
    phase h w z 2 0 ≤ phase h w (V B z) (J B z) 1 ∧
    phase h w (V B z) (J B z) 1 ≤ phase h w z 2 0+2 := by
  have r := a.2.2.1
  have k : 2^J B z * V B z = 3*(4*z)+4 := by unfold J V;split <;> norm_num <;> omega
  unfold phase
  rw [k,pow_one,pow_zero,one_mul,show (2:ℕ)^2=4 by decide,← Nat.div_div_eq_div_mul]
  rw [mul_comm 3 (4*z)]
  have r0 : (4*z*3+4)/3=4*z+1 := by omega
  rw [r0]
  refine ⟨Nat.div_le_div_right (by omega),?_⟩
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos (h+1-w))).mpr
  have := Nat.div_add_mod (4*z) (2^(h+1-w))
  have := Nat.mod_lt (4*z) (Nat.two_pow_pos (h+1-w))
  rw [Nat.succ_eq_add_one,add_mul,add_mul,mul_comm (4*z/_)]
  omega

def family (n : ℕ) := (range (2^height n)).filter (A (2^height n))
theorem finite {n : ℕ} (b : 3≤height n)
    (l : ∀ x∈clean n, x∈IslandPortGateOrdinary.ordinary n) :
    (clean n).card ≤ (dirty (2^depth n)).card + (family n).card*4 := by
  let N := 2^depth n
  have e : 2^height n=2*N := by
    unfold N depth
    rw [← pow_succ',Nat.sub_add_cancel (by omega : 1≤height n)]
  have m : N=4*2^(depth n-2) := by
    unfold N
    rw [show (4:ℕ)=2^2 by decide,← pow_add,Nat.add_sub_of_le (by unfold depth;omega : 2≤depth n)]
  let W := clean n \ dirty N
  have g : (clean n).card ≤ (dirty N).card+W.card := by
    unfold W;rw [card_sdiff,inter_comm];have := card_le_card (inter_subset_right (s₁:=clean n) (s₂:=dirty N));omega
  apply g.trans
  apply Nat.add_le_add_left
  rw [← card_range 4,← card_product]
  apply card_le_card_of_injOn (fun x => (4*(x/4)+1,x%4))
  · intro x a
    obtain ⟨u,v⟩ := mem_sdiff.mp a
    obtain ⟨r,_,s,c⟩ := IslandPortGateOrdinary.ok (l x u)
    have := (mem_erase.mp u).1
    have p : N≤4*(x/4)+1 := by omega
    have q : 4*(x/4)+1<2*N := by omega
    change (4*(x/4)+1,x%4)∈family n ×ˢ range 4
    simp only [mem_product, family,mem_filter,mem_range,A]
    refine ⟨⟨by omega,by omega,by omega,by omega,?_⟩,by omega⟩
    exact (endStep (by omega : N≤x) (by omega) p q.le v
      ⟨0,0,by decide,by decide,by unfold IslandPortRatioPhase.close;omega⟩).mp c
  intro x _ y _ t
  simp only [Prod.mk.injEq] at t
  omega

theorem many : ∃ K : ℕ, 0<K ∧ ∀ᶠ n in atTop, 2^height n≤K*(family n).card := by
  obtain ⟨C,c,g⟩ := dense
  obtain ⟨R,r⟩ := IslandPortRatioRate.bound
  refine ⟨8*C,by omega,?_⟩
  filter_upwards [g, lands, depthLarge.eventually (eventually_ge_atTop ((304*C*R+3)^2))]
    with n p l u
  have w : 304*C*R+3≤(depth n).sqrt := Nat.le_sqrt.mpr (by rwa [← sq])
  have t := Nat.sqrt_le_self (depth n)
  have b : 3≤height n := by unfold depth at *;omega
  have s := finite b (fun x a => (l x a).1)
  have m : 2*C*(dirty (2^depth n)).card ≤ 2^height n := by
    apply (Nat.mul_le_mul_left _ (size _)).trans
    rw [show 2*C*((marks (2^depth n)).card*152)=304*C*(marks (2^depth n)).card by ring]
    have q := r (depth n)
    by_cases h : R=0
    · rw [h,zero_mul] at q
      have f : (marks (2^depth n)).card=0 := by nlinarith
      rw [f,mul_zero];exact Nat.zero_le _
    apply Nat.le_of_mul_le_mul_left _ (show 0<R by omega)
    rw [← mul_assoc,mul_comm R]
    apply (Nat.mul_le_mul_right _ (by omega : 304*C*R≤1+(depth n).sqrt)).trans
    exact q.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)))
  nlinarith only [p,m,Nat.mul_le_mul_left C s]
#print axioms many
#print axioms real
#print axioms near
#print axioms inj
end
end IslandPortRatioOrd
