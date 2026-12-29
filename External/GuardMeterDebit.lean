-- Lean 4.30.0-rc2. Uniform summable debit for adaptive lists on either arm.
import GuardMeterRoots
namespace GuardMeterDebit
open GuardMeterRoots CrossScale Clock24 GuardRunStack IslandRestartMass
open PrimitiveRoots WordCover Finset Classical
noncomputable section
abbrev Menu := ℕ → Finset ℕ
def Legal (h : ℕ) (A : Menu) := ∀ y<width h,(A y).card≤slots h
def paidAt (h b : ℕ) (A : Menu) (x : ℕ) :=
  ¬failure h x ∧ Hit (depth h) A (x+b)

theorem cost (h : ℕ) (v : 4096≤h) :
    width h*(slots h*(depth h+1))≤14*((h+1)*2^cut h) := by
  have m : 12≤h.log2 := (Nat.le_log2 (by omega : h≠0)).mpr v
  have p (i : ℕ) (e : 12≤ i) : 128*(i+1)≤2^i := by
    induction i,e using Nat.le_induction with
    | base => decide
    | succ i _ ih => rw [pow_succ];omega
  have := (p _ m).trans ((Nat.le_log2 (by omega : h≠0)).mp (Nat.le_refl _))
  unfold width slots depth
  rw [←mul_assoc,←pow_add,mul_comm _ (14*(h/8)+1),←mul_assoc]
  exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) (by unfold GuardRunStack.cut;omega))

theorem arm {h b : ℕ} (v : 4096≤h) (e : b≤1) {A : Menu} (g : Legal h A) :
    tally (paidAt h b A) (2*2^h)≤14*((h+1)*2^cut h) := by
  apply le_trans _ (cost h v)
  apply cover _ _ _ b _ A _ g
  intro x X r
  have t : IslandRestartClock.Track (h/8) (x+b) := by
    rcases r with ⟨f,_⟩
    unfold IslandRestartMass.failure at f
    push Not at f
    rcases (show b=0 ∨ b=1 by omega) with rfl|rfl
    · exact f.1
    exact f.2
  exact ⟨contract v (by omega) t,r.2⟩

def fee (h : ℕ) : ℝ := ((h:ℝ)+1)*2^(cut h)/2^h
theorem finiteFee : Summable fee := by
  have a := Real.summable_one_div_nat_pow.mpr (by decide : 1<(2:ℕ))
  apply (summable_nat_add_iff 128).mp
  apply Summable.of_nonneg_of_le (fun i => by unfold fee;positivity) _
    ((summable_nat_add_iff 128).mpr a)
  exact fun i => pay _ (by omega)

def charge (h : ℕ) := rate failure h + 28*fee h
theorem finiteCharge : Summable charge := paid.add (finiteFee.mul_left 28)

def rest (h : ℕ) (P : ℕ → Prop) (A B : Menu) (x : ℕ) :=
  P x ∧ ¬failure h x ∧ ¬Hit (depth h) A x ∧ ¬Hit (depth h) B (x+1)

theorem debit {h : ℕ} (v : 4096≤h) (P : ℕ → Prop) {A B : Menu}
    (a : Legal h A) (b : Legal h B) :
    (tally P (2*2^h):ℝ)/2^h ≤ charge h+(tally (rest h P A B) (2*2^h):ℝ)/2^h := by
  have c (N : ℕ) : tally P N≤tally (failure h) N+tally (paidAt h 0 A) N+
      tally (paidAt h 1 B) N+tally (rest h P A B) N := by
    unfold tally
    induction N with
    | zero => exact le_rfl
    | succ n ih =>
      simp only [OddCharge.bill,paidAt,rest,Nat.add_zero,bit] at ih ⊢
      split_ifs <;> first | omega | tauto
  have w := c (2*2^h)
  have f := arm v (by decide : 0≤1) a
  have g := arm v (by decide : 1≤1) b
  have z : (tally P (2*2^h):ℝ) ≤ tally (failure h) (2*2^h)+
      28*((h:ℝ)+1)*2^cut h+tally (rest h P A B) (2*2^h) := by
    exact_mod_cast (show tally P (2*2^h)≤tally (failure h) (2*2^h)+
      28*(h+1)*2^cut h+tally (rest h P A B) (2*2^h) by
        rw [mul_assoc 28];omega)
  apply (div_le_div_of_nonneg_right z (by positivity)).trans
  unfold charge rate fee
  exact le_of_eq (by ring)
#print axioms debit
#print axioms finiteCharge
end
end GuardMeterDebit
