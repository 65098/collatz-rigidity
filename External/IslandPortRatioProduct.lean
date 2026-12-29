-- Lean 4.30.0-rc2. Exact adjacency imposes a bilinear price.
import IslandPortRatioTwin
namespace IslandPortRatioProduct
open CrossScale Clock24 GateTest FloorVisits
def E (a b : ℕ) := 2*a*b+2*(a+b)
def U (x y t : ℕ) := 3^odds y t * run x t
theorem unit (x t : ℕ) (h : 0 < odds x t) : run x t%3≠0 := by
  induction t with
  | zero => simp [odds] at h
  | succ t ih =>
    rw [odds] at h
    rw [run]
    unfold T
    split
    · have := ih (by omega);omega
    omega
theorem neq {x y : ℕ} (d : ¬(Converges x ↔ Converges y)) (t : ℕ) : U x y t ≠ U y x t := by
  have f {x y : ℕ} (l : odds x t < odds y t) (e : U x y t=U y x t) : False := by
    obtain ⟨k,r⟩ := Nat.exists_eq_add_of_le l.le
    unfold U at e
    rw [r,pow_add,mul_assoc] at e
    have m := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 3^odds x t) e
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
    rw [pow_succ',mul_assoc] at m
    exact unit y t (by omega) (by omega)
  intro e
  rcases lt_trichotomy (odds x t) (odds y t) with l|l|l
  · exact f l e
  · unfold U at e
    rw [l] at e
    have m := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 3^odds y t) e
    exact d ((WordCover.reach x t).trans (by rw [m];exact (WordCover.reach y t).symm))
  exact f l e.symm

theorem grow (a b : ℕ) :
    2^E a b*(3+3^b) ≤ 2^E (a+1) b := by
  have h : 3+3^b≤2^(2*b+2) := by
    rw [pow_add,pow_mul]
    have := Nat.pow_le_pow_left (show 3≤2^2 by decide) b
    have := Nat.one_le_pow b (2^2) (by decide)
    omega
  apply (Nat.mul_le_mul_left _ h).trans_eq
  rw [← pow_add,show E a b+(2*b+2)=E (a+1) b by unfold E;ring]
theorem evenodd (a b : ℕ) :
    2^E a b*3≤2^E a (b+1) := by
  apply (Nat.mul_le_mul_left _ (by decide : 3≤2^2)).trans
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by unfold E;nlinarith)

theorem localBound {A B a b t : ℕ}
    (h : 2^t*(3^b*A)≤2^t*(3^a*B)+2^E a b)
    (p : 2^t≤2^E a b) :
    2^(t+1)*(3^(b+B%2)*T A)≤2^(t+1)*(3^(a+A%2)*T B)+2^E (a+A%2) (b+B%2) := by
  have i : 2*T A=3^(A%2)*A+A%2 := by
    unfold T
    split
    next e => rw [e];simp;omega
    next e => rw [show A%2=1 by omega];simp;omega
  have j : 2*T B=3^(B%2)*B+B%2 := by
    unfold T
    split
    next e => rw [e];simp;omega
    next e => rw [show B%2=1 by omega];simp;omega
  rw [pow_succ,mul_assoc (2^t),mul_assoc (2^t),mul_left_comm 2,mul_left_comm 2,i,j,pow_add,pow_add]
  rcases show A%2=0 ∨ A%2=1 by omega with l|l <;>
    rcases show B%2=0 ∨ B%2=1 by omega with r|r <;> rw [l,r] <;> simp only [pow_zero,pow_one,add_zero,mul_one,one_mul]
  · exact h
  · nlinarith only [h,evenodd a b,Nat.zero_le (2^t*3^a)]
  · have q := Nat.mul_le_mul_right (3^b) p
    nlinarith only [h,q,grow a b,Nat.zero_le (2^E a b),Nat.zero_le (2^E a b*3^b)]
  have q := Nat.mul_le_mul_right (3^b) p
  have w : 2^E (a+1) b * 2^2 ≤ 2^E (a+1) (b+1) := by rw [← pow_add];exact Nat.pow_le_pow_right (by decide) (by unfold E;nlinarith)
  nlinarith only [h,q,grow a b,w,Nat.zero_le (2^t*3^a),Nat.zero_le (2^E (a+1) b)]

theorem sym (a b : ℕ) : E a b=E b a := by unfold E;ring
theorem product {x : ℕ} (d : ¬(Converges x ↔ Converges (x+1))) (t : ℕ) :
    t≤E (odds x t) (odds (x+1) t) := by
  let y := x+1
  have h (s : ℕ) :
      2^s*U x y s ≤ 2^s*U y x s + 2^E (odds x s) (odds y s) ∧
      2^s*U y x s ≤ 2^s*U x y s + 2^E (odds y s) (odds x s) ∧
      2^s ≤ 2^E (odds x s) (odds y s) := by
    induction s with
    | zero => simp [U,E,odds,run,y];omega
    | succ s ih =>
      have a := localBound ih.1 ih.2.2
      have b := localBound ih.2.1 (by rw [sym (odds y s)];exact ih.2.2)
      have m : 2^(s+1)*U x y (s+1)≤2^(s+1)*U y x (s+1)+2^E (odds x (s+1)) (odds y (s+1)) := by
        simpa only [U,odds,run] using a
      have l : 2^(s+1)*U y x (s+1)≤2^(s+1)*U x y (s+1)+2^E (odds y (s+1)) (odds x (s+1)) := by
        simpa only [U,odds,run] using b
      refine ⟨m,l,?_⟩
      rw [sym (odds y (s+1))] at l
      rcases lt_or_gt_of_ne (show U x y (s+1)≠U y x (s+1) from neq d _) with g|g
      · have := Nat.mul_le_mul_left (2^(s+1)) g
        rw [Nat.mul_succ] at this;omega
      have := Nat.mul_le_mul_left (2^(s+1)) g
      rw [Nat.mul_succ] at this;omega
  exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (h t).2.2
#print axioms product

theorem delay {h b x z i : ℕ} (l : 2^h≤x) (f : Landing (2^b) x z i) :
    h+odds x i ≤ i+b := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
  rw [add_comm h,pow_add,pow_add]
  exact (Nat.mul_le_mul (Nat.pow_le_pow_left (by decide : 2≤3) _) l).trans
    ((OddCharge.ordered x i).trans (Nat.mul_le_mul_left _ (f.1.trans_le f.2.1)))
theorem mono {x t u : ℕ} (l : t≤u) : odds x t≤odds x u := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [ChargeLanding.splitOdds];omega
theorem landing {h b x z v i j : ℕ} (l : 2^h≤x) (d : ¬(Converges x ↔ Converges (x+1)))
    (f : Landing (2^b) x z i) (g : Landing (2^b) (x+1) v j) :
    h+min (odds x i) (odds (x+1) j)+2 ≤ b+2*(odds x i+1)*(odds (x+1) j+1) := by
  have p := product d (min i j)
  have q := delay l f
  have r := delay (l.trans (Nat.le_succ _)) g
  have s := mono (x:=x) (min_le_left i j)
  have t := mono (x:=x+1) (min_le_right i j)
  have m := Nat.mul_le_mul s t
  have w : min i j≤E (odds x i) (odds (x+1) j) := by unfold E at *;nlinarith only [p,s,t,m]
  have a : h+min (odds x i) (odds (x+1) j)≤b+E (odds x i) (odds (x+1) j) := by
    have u := min_le_left (odds x i) (odds (x+1) j)
    have v0 := min_le_right (odds x i) (odds (x+1) j)
    have u0 : h+min (odds x i) (odds (x+1) j)≤min i j+b := by
      rw [← min_add_add_right];exact le_min ((Nat.add_le_add_left u h).trans q) ((Nat.add_le_add_left v0 h).trans r)
    omega
  unfold E at a
  nlinarith only [a]
#print axioms landing
end IslandPortRatioProduct
