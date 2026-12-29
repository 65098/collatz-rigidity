-- Lean 4.30.0-rc2. Integer parity moment on every complete binary interval.
import GuardClockTail
import PeriodSite
namespace Q3ParityShell
open Finset CrossScale Clock24

def weight (x h : ℕ) := 3^(odds x h)*2^(h-odds x h)
def cut (h : ℕ) := 97*h/100
theorem length (x h : ℕ) : odds x h≤h := by
  induction h with
  | zero => simp [odds]
  | succ h ih => rw [odds];omega

theorem step (x h : ℕ) :
    weight x (h+1)+weight (x+2^h) (h+1)=5*weight x h := by
  have e := DeepFork.shadow x 1 h
  simp only [mul_one] at e
  have o : 3^odds x h%2=1 := by rw [Nat.pow_mod];simp
  have f : (run x h+3^odds x h)%2+run x h%2=1 := by omega
  have := length x h
  unfold weight
  rw [odds,odds.eq_2 (x+2^h) h,e.1,e.2]
  have b : h+1-odds x h=h-odds x h+1 := by omega
  rcases (show run x h%2=0 ∨ run x h%2=1 by omega) with u|u
  · have w : (run x h+3^odds x h)%2=1 := by omega
    rw [w,u,add_zero,Nat.add_sub_add_right,b,pow_succ,pow_succ]
    ring
  have w : (run x h+3^odds x h)%2=0 := by omega
  rw [w,u,add_zero,Nat.add_sub_add_right,b,pow_succ,pow_succ]
  ring

theorem moment (m h : ℕ) :
    (∑ i∈range (2^h),weight (m+i) h)=5^h := by
  induction h with
  | zero => simp [weight,odds]
  | succ h ih =>
    rw [pow_succ 2,mul_two,sum_range_add,←sum_add_distrib,pow_succ' 5,←ih,mul_sum]
    apply sum_congr rfl
    intro i _
    rw [add_comm (2^h),←add_assoc]
    exact step _ _

theorem price {h x : ℕ} (p : 61*h≤100*odds x h) :
    (5^h)^100 ≤ 2^(97*h)*(weight x h)^100 := by
  let d := 100*odds x h-61*h
  have a : 39*h=(h-odds x h)*100+d := by unfold d;have := length x h;omega
  have b : odds x h*100=61*h+d := by unfold d;omega
  rw [←pow_mul,mul_comm h,pow_mul]
  apply (Nat.pow_le_pow_left (by decide : 5^100≤(2^97)*(3^61*2^39)) h).trans
  unfold weight
  rw [mul_pow,mul_pow,mul_pow,←pow_mul,←pow_mul,←pow_mul,←pow_mul,←pow_mul,a,b,
    pow_add 3,pow_add 2]
  apply Nat.mul_le_mul_left
  rw [mul_comm (2^((h-odds x h)*100)),←mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _))

theorem heavy {h : ℕ} {S : Finset ℕ} (p : ∀ x∈S,61*h≤100*odds x h)
    (w : (∑ x∈S,weight x h)≤5^h) : S.card < 2^(cut h+1) := by
  rcases S.eq_empty_or_nonempty with e|s
  · rw [e,card_empty];exact Nat.two_pow_pos _
  obtain ⟨x,X,l⟩ := exists_min_image S (fun x => weight x h) s
  have u := (sum_le_sum l).trans w
  rw [sum_const,smul_eq_mul] at u
  have z := (Nat.pow_le_pow_left u 100).trans (price (p _ X))
  rw [mul_pow] at z
  have t := Nat.le_of_mul_le_mul_right z (by unfold weight;positivity)
  by_contra! r
  have k := (Nat.pow_le_pow_left r 100).trans t
  rw [←pow_mul] at k
  have := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp k
  unfold cut at this;omega

theorem high (m h : ℕ) {S : Finset ℕ}
    (rangeS : ∀ x∈S,m≤x ∧ x<m+2^h) (p : ∀ x∈S,61*h≤100*odds x h) :
    S.card<2^(cut h+1) := by
  apply heavy p
  rw [←moment m h]
  let f := fun x : ℕ => x-m
  have i : Set.InjOn f S := by
    intro x X y Y e
    have := rangeS x X
    have := rangeS y Y
    unfold f at e;omega
  have l : S.image f⊆range (2^h) := by
    intro j J
    obtain ⟨x,X,rfl⟩ := mem_image.mp J
    apply mem_range.mpr;have := rangeS x X;unfold f;omega
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg l (fun _ _ _ => Nat.zero_le _))
  rw [sum_image i]
  apply sum_le_sum
  intro x X
  rw [show m+f x=x from Nat.add_sub_of_le (rangeS x X).1]

#print axioms moment
#print axioms high
end Q3ParityShell
