-- Lean 4.30-rc2. Arbitrary endpoint after h steps.
import GuardRunStack
import Mathlib.Data.Nat.ModEq
namespace GuardRunPrefix
open GuardRunEscape GuardRunBoundary GuardRunPack GuardTwoRuns PrimitiveRoots WordCover Classical

theorem truncate {r x z i} (p : Path r x z i) {d : ℕ} (l : d ≤ i) :
    ∃ y, Path r x y d := by
  induction p generalizing d with
  | stop => rw [show d=0 by omega];exact ⟨_,.stop _⟩
  | @step r h j q b z i e p ih =>
    by_cases a : h+j≤d
    · obtain ⟨y,v⟩ := ih (d:=d-(h+j)) (by omega)
      exact ⟨y,by simpa only [Nat.add_sub_of_le a] using Path.step e v⟩
    by_cases m : h≤d
    · have g : 2^(d-h)*(2^(j-(d-h))*b)+1=3^h*q := by
        rw [← Nat.mul_assoc,← Nat.pow_add,show d-h+(j-(d-h))=j by omega,e]
      have f := Path.step g (.stop _)
      rw [Nat.add_zero,Nat.add_sub_of_le m] at f
      exact ⟨_,pad f (by omega)⟩
    have u : 0<q := by by_cases t : q=0; · simp [t] at e
                       omega
    let v := 2^(h-d)*q
    have g : 2^0*(3^d*v-1)+1=3^d*v := by
      have b : 0<v := Nat.mul_pos (Nat.two_pow_pos _) u
      have := Nat.mul_pos (Nat.pow_pos (by decide : 0<3) (n:=d)) b
      rw [pow_zero,one_mul];omega
    have f := Path.step g (.stop _)
    have w : 2^d*v=2^h*q := by
      unfold v;rw [← Nat.mul_assoc,← Nat.pow_add,show d+(h-d)=h by omega]
    rw [w] at f
    exact ⟨_,pad f (by omega)⟩

inductive Trace (k : ℕ) : ℕ → ℕ → ℕ → Prop where
 | stop (x) : Trace k 0 x 0
 | step {h j q b w i : ℕ} (e : 2^j*b+1=3^h*q) (p : Trace k w b i) :
    Trace k (put k h (put k j w)) (2^h*q-1) (h+j+i)

theorem rigid {k w x y i} (a : Trace k w x i) (b : Trace k w y i) :
    Nat.ModEq (2^i) x y := by
  induction a generalizing y with
  | stop => simp [Nat.ModEq,Nat.mod_one]
  | @step h j q v w i e p ih =>
    generalize g : put k h (put k j w)=c at b
    generalize a : h+j+i=n at b
    cases b with
    | stop => exact False.elim (Nat.ne_of_gt (posPut _ _ _) g)
    | @step h' j' q' v' w' i' f l =>
      obtain ⟨rfl,u⟩ := inject g
      obtain ⟨rfl,rfl⟩ := inject u
      have zz : i=i' := by omega
      subst i'
      have z := ((ih l).mul_left' (2^j)).add_right 1
      rw [e,f,← Nat.pow_add] at z
      have cop : Nat.Coprime (2^(j+i)) (3^h) :=
        ((by decide : Nat.Coprime 2 3).pow_left _).pow_right _
      have d := (Nat.ModEq.cancel_left_of_coprime cop z).mul_left' (2^h)
      rw [← Nat.pow_add,← Nat.add_assoc] at d
      apply Nat.ModEq.add_right_cancel' 1
      rw [(block e).1,(block f).1]
      exact d
theorem traceCode (k : Nat) {r x z i} (p : Path r x z i) :
    ∃ w<2^(bits k r i), Trace k w x i := by
  induction p with
  | stop => exact ⟨0,Nat.two_pow_pos _,.stop _⟩
  | @step r h j q b z i e _ ih =>
    obtain ⟨w,l,f⟩ := ih
    refine ⟨_,?_,.step e f⟩
    have v := GuardRunPack.size k h _ _ (GuardRunPack.size k j _ _ l)
    apply Nat.lt_of_lt_of_le v
    apply Nat.pow_le_pow_right (by decide)
    have u : h/2^k+j/2^k+i/2^k≤(h+j+i)/2^k := by
      apply (Nat.le_div_iff_mul_le (Nat.two_pow_pos k)).mpr
      rw [Nat.add_mul,Nat.add_mul]
      exact Nat.add_le_add (Nat.add_le_add (Nat.div_mul_le_self _ _) (Nat.div_mul_le_self _ _))
        (Nat.div_mul_le_self _ _)
    unfold bits;rw [Nat.mul_succ (2*(k+1)) r];omega

open GuardRunStack
def Dense (h d t : ℕ) := ∀ r z i, h+1≤ i → Path r (2*t+d) z i →
  cut h < (h+1)/2+4*r

theorem same {h d x y : ℕ} (l : 2^h≤x) (u : x<2*2^h)
    (l' : 2^h≤y) (u' : y<2*2^h)
    (e : Nat.ModEq (2^(h+1)) (2*x+d) (2*y+d)) : x=y := by
  rw [pow_succ'] at e
  have e := Nat.ModEq.add_right_cancel' d e
  have a : Nat.ModEq (2^h) x y := Nat.ModEq.mul_left_cancel' (by decide : 2≠0) e
  let m := 2^h
  have f : Nat.ModEq m (x-m) (y-m) := by
    apply Nat.ModEq.add_right_cancel' m
    rw [Nat.sub_add_cancel l,Nat.sub_add_cancel l']
    exact a
  unfold Nat.ModEq at f
  unfold m at f
  rw [Nat.mod_eq_of_lt (by omega : x-2^h<2^h),Nat.mod_eq_of_lt (by omega : y-2^h<2^h)] at f
  omega

theorem budget (P : ℕ → Prop) (h d : ℕ) (l : ∀ t, P t → 2^h≤t) :
    tally P (2*2^h) ≤ 2^(cut h)+tally (fun t => P t ∧ Dense h d t) (2*2^h) := by
  have u : tally (fun t => P t ∧ ¬Dense h d t) (2*2^h) ≤ 2^(cut h) := by
    apply FloorUnion.cover _ (fun w t => 2^h≤t ∧ Trace 1 w (2*t+d) (h+1))
    · rintro t _ ⟨p,g⟩
      unfold Dense at g
      push Not at g
      obtain ⟨r,z,i,a,f,e⟩ := g
      obtain ⟨y,b⟩ := truncate f a
      obtain ⟨w,v,c⟩ := traceCode 1 b
      exact ⟨w,v.trans_le (Nat.pow_le_pow_right (by decide) e),l t p,c⟩
    · rintro w _ x a y b ⟨m,c⟩ ⟨n,e⟩
      exact same m a n b (rigid c e)
  apply Nat.le_trans (GuardRunPack.split P (fun t => P t ∧ ¬Dense h d t) _)
  apply Nat.add_le_add u
  unfold tally
  apply HubVariance.mono
  intro t _
  by_cases p : P t <;> simp [bit,p]

theorem transfer (P : ℕ → ℕ → Prop) (p : ∀ h t, P h t → 2^h≤t)
    (g : ¬Summable (GuardRunStack.rate P)) (d : ℕ) :
    ¬Summable (GuardRunStack.rate (fun h t => P h t ∧ Dense h d t)) := by
  intro s
  apply g
  have a := Real.summable_one_div_nat_pow.mpr (by decide : 1<(2:ℕ))
  apply (summable_nat_add_iff 128).mp
  apply Summable.of_nonneg_of_le (fun i => by unfold GuardRunStack.rate;positivity) _
    ((summable_nat_add_iff 128).mpr (a.add s))
  intro i
  let h := i+128
  have v := budget (P h) h d (p h)
  have u : (tally (P h) (2*2^h) : ℝ)≤2^(cut h)+
      (tally (fun t => P h t ∧ Dense h d t) (2*2^h) : ℝ) := by exact_mod_cast v
  apply le_trans (div_le_div_of_nonneg_right u (by positivity))
  rw [add_div]
  apply add_le_add _ le_rfl
  apply le_trans _ (pay h (by unfold h;omega))
  exact div_le_div_of_nonneg_right (le_mul_of_one_le_left (by positivity) (by simp)) (by positivity)

#print axioms transfer
end GuardRunPrefix
