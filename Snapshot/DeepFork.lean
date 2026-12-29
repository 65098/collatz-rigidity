import TwoShifts
namespace DeepFork
open ChargeLanding TwoShifts PhaseFork SiblingHub LandingSpread Clock24 CrossScale

def gap (N r B : Nat) := B*(N/(8*r*B)+1)

theorem bounds (N r B : Nat) (hr : 0<r) (hb : 0<B) (h : 8*r*B≤N) :
    B ∣ gap N r B ∧ N≤8*r*gap N r B ∧ 4*r*gap N r B≤N ∧ 4*gap N r B≤N := by
  let k := 8*r*B
  have p : 0<k := Nat.mul_pos (by omega) hb
  have a := Nat.mod_add_div N k
  have b := Nat.mod_lt N p
  have e : 8*r*gap N r B = k*(N/k)+k := by
    unfold gap
    rw [← Nat.mul_assoc,Nat.mul_succ]
  have g : k≤N := h
  have f : 8*r*gap N r B = 2*(4*r*gap N r B) := by
    rw [← Nat.mul_assoc 2,← Nat.mul_assoc 2]
  have w := Nat.mul_le_mul_right (gap N r B) hr
  rw [Nat.one_mul] at w
  rw [Nat.mul_assoc 4] at f
  refine ⟨⟨_,rfl⟩,?_,?_,?_⟩
  · omega
  · rw [Nat.mul_assoc 4];omega
  · omega

theorem shadow (x d k : Nat) :
    odds (x+2^k*d) k = odds x k ∧
    run (x+2^k*d) k = run x k+3^(odds x k)*d := by
  induction k generalizing x d with
  | zero => simp [odds,run]
  | succ k ih =>
    have e : x+2^(k+1)*d = x+2*(2^k*d) := by
      rw [Nat.pow_succ,Nat.mul_comm (2^k) 2,Nat.mul_assoc]
    have t : T (x+2*(2^k*d)) = T x+2^k*(3^(x%2)*d) := by
      by_cases b : x%2=0
      · rw [b,Nat.pow_zero,Nat.one_mul];unfold T; split <;> omega
      · rw [show x%2=1 by omega,Nat.pow_one,Nat.mul_left_comm (2^k) 3]
        unfold T;split <;> omega
    have s (y : Nat) : odds y (k+1)=y%2+odds (T y) k ∧
        run y (k+1)=run (T y) k := by
      rw [Nat.add_comm k 1,splitOdds,shifted];simp [odds,run]
    rw [e,(s _).1,(s _).2,(s x).1,(s x).2,t,(ih _ _).1,(ih _ _).2,
        show (x+2*(2^k*d))%2=x%2 by omega,Nat.pow_add]
    constructor
    · rfl
    · ac_rfl

theorem deep (i j : Nat → Nat) (N x D r u v M H k h : Nat)
    (pr : 0<r) (pn : 8*r*(2^k*3^h)≤N) (lo : N≤x) (hi : x<2*N) (far : N≤D)
    (pu : 0<u) (pv : 0<v) (cap : (128*r+1)*H ≤ 3*M+4) :
    let t := gap N r (2^k*3^h)
    (∀ s≤k, odds (x+t) s=odds x s ∧
      ∃ b, run (x+t) s=run x s+3^(h+odds x s)*b) ∧
    (D-t)%3^h=D%3^h ∧
    ¬(Inside i j x D r u v M H ∧ Inside i j (x+t) (D-t) r u v M H) := by
  let t := gap N r (2^k*3^h)
  have hb : 0 < 2^k*3^h := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  obtain ⟨⟨d,g⟩,a,b,c⟩ := bounds _ _ _ pr hb pn
  change t = _ at g
  change N≤8*r*t at a
  change 4*r*t≤N at b
  change 4*t≤N at c
  have q : 0<N := Nat.lt_of_lt_of_le (Nat.mul_pos (by omega) hb) pn
  refine ⟨?_,?_,?_⟩
  · intro s sk
    have e : t=2^s*(3^h*(2^(k-s)*d)) := by
      rw [g,show 2^k=2^s*2^(k-s) by rw [← Nat.pow_add,Nat.add_sub_of_le sk]]
      ac_rfl
    change odds (x+t) s=_ ∧ ∃ b, run (x+t) s=_
    rw [e,(shadow _ _ _).1,(shadow _ _ _).2]
    refine ⟨rfl,2^(k-s)*d,?_⟩
    rw [Nat.pow_add];ac_rfl
  · change (D-t)%3^h=D%3^h
    have e : D = D-t+3^h*(2^k*d) := by
      rw [show 3^h*(2^k*d)=t by rw [g];ac_rfl];omega
    conv => rhs;rw [e,Nat.add_mul_mod_self_left]
  · rintro ⟨⟨cx,l,m,ex⟩,⟨cy,o,p,ey⟩⟩
    have eq : x+t+(D-t)=x+D := by omega
    change Edge (x+t) _ _ (x+t+(D-t)) (j (x+t+(D-t))) _ _ _ _ at ey
    rw [eq] at ey
    apply jointFork x (x+t) (x+D) _ _ _ _ _ _ _ r u v M H (by omega) (by omega)
      pu pv pr (by omega) _ _ cx cy cap ex ey
    · rw [Nat.add_sub_cancel_left,show 16*r=2*(8*r) by omega,Nat.mul_assoc];omega
    · rw [Nat.add_sub_cancel_left];omega
#print axioms deep
end DeepFork
