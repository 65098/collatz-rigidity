-- Lean 4.30.0-rc2. Finite version of GuardArmDrift.growth and lower.
import GuardArmStrip
namespace GuardClockWindow
open GuardArmStrip GuardArmLayers GateTest Clock24 CrossScale ChargeLanding Filter OrbitWindows
theorem growth {y : ℕ} (i : ℕ) (q : ∀ j≤ i, 32≤run y j) :
    (2^i*run y i)^5 ≤ 2^(8*odds y i)*y^5 := by
  induction i with
  | zero => simp [run,odds]
  | succ i ih =>
    have l := q i (by omega)
    rw [odds,run,pow_succ 2 i,mul_assoc]
    by_cases e : run y i%2=0
    · rw [e,add_zero,show 2*T (run y i)=run y i by unfold T;rw [if_pos e];omega]
      exact ih (fun j l => q j (by omega))
    rw [show run y i%2=1 by omega,Nat.mul_succ,pow_add 2 (8*odds y i),mul_comm _ (2^8),mul_assoc]
    apply le_trans _ (Nat.mul_le_mul_left _ (ih (fun j l => q j (by omega))))
    have a : 32*(2*T (run y i))≤97*run y i := by unfold T;rw [if_neg e];omega
    have b := Nat.mul_le_mul_left (2^i) a
    rw [mul_left_comm (2^i) 32,mul_left_comm (2^i) 97] at b
    have c := Nat.pow_le_pow_left b 5
    rw [mul_pow,mul_pow 97] at c
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0<32^5)
    rw [← mul_assoc (32^5) (2^8)]
    exact c.trans (Nat.mul_le_mul_right _ (by decide : 97^5≤32^5*2^8))

theorem lower {y h : ℕ} (b : y≤2^(h+1)) (i : ℕ) (q : ∀ j≤ i, 32≤run y j) :
    5*(i+5)≤8*odds y i+5*(h+1) := by
  have v := (Nat.pow_le_pow_left (Nat.mul_le_mul_left (2^i) (q i (by omega))) 5).trans
    ((growth i q).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left b 5)))
  rw [show 32=2^5 by decide,← pow_add,← pow_mul,← pow_mul,← pow_add] at v
  have := Nat.le_of_not_gt fun l => Nat.not_lt_of_ge v (pow_lt_pow_right₀ (by decide) l)
  omega

theorem delay : ∃ d : ℕ, ∀ x, 0<x → x<32 → ∃ i≤d, run x i=1 := by
  suffices ∀ n≤32, ∃ d : ℕ, ∀ x, 0<x → x<n → ∃ i≤d, run x i=1 from this 32 le_rfl
  intro n
  induction n with
  | zero => exact fun _ => ⟨0,fun _ _ v => by omega⟩
  | succ n ih =>
    intro l
    obtain ⟨d,u⟩ := ih (by omega)
    by_cases p : 0<n
    · obtain ⟨j,v⟩ := GuardArmDrift.small n p (by omega)
      refine ⟨d+j,fun x a b => ?_⟩
      by_cases e : x=n
      · subst x;exact ⟨j,by omega,v⟩
      obtain ⟨i,h,w⟩ := u x a (by omega)
      exact ⟨i,by omega,w⟩
    exact ⟨0,fun _ _ _ => by omega⟩

def Wait (x d : ℕ) := ∀ j≤d, run x j≠1

theorem window : ∃ d : ℕ, ∀ T L x : ℕ, 0<x → x+1≤2^(T+1) →
    (run x T≤2 ∧ Wait (x+1) (10*(T+L)+d) → Strip T L x) ∧
    (Strip T L x → run x T≤2 ∧ Wait (x+1) ((5*(T+L)+15)/4)) := by
  obtain ⟨d,u⟩ := delay
  refine ⟨d,fun T L x p b => ⟨?_,?_⟩⟩
  · rintro ⟨a,w⟩ j
    let t := T+j.val
    have m : ∀ i≤t+9*t, 32≤run (x+1) i := by
      intro i r
      by_contra! v
      obtain ⟨k,l,z⟩ := u _ (GateTest.pos _ _ (Nat.succ_pos x)) v
      exact w (i+k) (by unfold t at r;omega) (by rw [shifted,z])
    have c := lower (h:=t) (b.trans (Nat.pow_le_pow_right (by decide) (by unfold t;omega))) _ m
    rw [splitOdds] at c
    have o := Competition.oddsBound (x+1) t
    have q := GateTest.pos _ T p
    constructor
    · rw [shifted]
      rcases (show run x T=1 ∨ run x T=2 by omega) with e|e
      · have := GuardImpostor.pair j.val;rw [e];omega
      cases j.val with
      | zero => rw [run];exact a
      | succ k =>
        rw [e,show k+1=1+k by omega,shifted,show run 2 1=1 by rfl]
        have := GuardImpostor.pair k;omega
    change 37*t+20≤8*odds (run (x+1) t) (9*t)
    omega
  intro s
  have a : Test T x := s ⟨0,by omega⟩
  exact ⟨a.1,fun j l e => by have := (ends s p).2 j e;omega⟩

theorem exact (T N : ℕ) : ∀ᶠ L in atTop, ∀ x<N, 0<x → x+1≤2^(T+1) →
    (Strip T L x ↔ run x T≤2 ∧ ¬Converges (x+1)) := by
  obtain ⟨d,v⟩ := window
  induction N with
  | zero => exact Eventually.of_forall fun _ _ a => by omega
  | succ n ih =>
    have z : ∀ᶠ L in atTop, Wait (n+1) ((5*(T+L)+15)/4) → ¬Converges (n+1) := by
      by_cases q : Converges (n+1)
      · obtain ⟨i,e⟩ := q
        filter_upwards [eventually_ge_atTop i] with L l
        exact fun w => False.elim (w i (by omega) e)
      exact Eventually.of_forall fun _ _ => q
    filter_upwards [ih,z] with L a b
    intro x l p r
    by_cases e : x=n
    · subst x
      obtain ⟨g,f⟩ := v T L n p r
      exact ⟨fun s => ⟨(f s).1,b (f s).2⟩,fun h => g ⟨h.1,fun i _ t => h.2 ⟨i,t⟩⟩⟩
    exact a x (by omega) p r

#print axioms window
#print axioms exact
end GuardClockWindow
