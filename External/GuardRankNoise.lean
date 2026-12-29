-- Lean 4.30.0-rc2. Additive intercept is small on the actual retained pool.
import GuardRankGap
namespace GuardRankNoise
open GuardRankReal StripNoise IslandLadderLog StripClockCost OddCharge
open ActiveWalk SummitTree CrossScale Clock24
def Regular (R x n : ℕ) := ∀ i≤n, 2*odds x i≤ i+R ∧ i≤2*odds x i+R

theorem safe {h x : ℕ} (l : 2^128≤h) (a : ¬noise h x) :
    Regular (radius h+1) x (h+1) := by
  have z : ¬deviant h x h := by
    intro g
    have s := StripSpan.small l
    exact a ⟨0,by omega,0,by omega,by simp [IslandRestart.First,IslandRestart.Hit,odds],
      by simpa [StripNoise.event,run] using g⟩
  unfold deviant at z
  push Not at z
  intro i p
  by_cases b : i≤h
  · have := z i b;omega
  have := z h le_rfl
  rw [show i=h+1 by omega,odds];omega

theorem upper {R x n : ℕ} (p : Regular R x n) :
    top x n≤OddCharge.base x n + n*2^(n+2*R) := by
  have a (i : ℕ) (l : i≤n) : OddCharge.loss x i≤ i*2^(2*odds x i+R) := by
    induction i with
    | zero => simp [OddCharge.loss,top,OddCharge.base,run,odds]
    | succ i ih =>
      have h := ih (by omega)
      have k := Nat.pow_le_pow_right (by decide : 0<2) (p i (by omega)).2
      rw [exactLoss,odds]
      split
      next e => rw [e,Nat.add_zero,Nat.succ_mul];simp only [Nat.add_zero];exact h.trans (Nat.le_add_right _ _)
      next e =>
        have q : run x i%2=1 := by omega
        rw [q,show 2*(odds x i+1)+R=2*odds x i+R+2 by omega,pow_add,Nat.succ_mul,
          ← mul_assoc];linarith only [h,k,Nat.zero_le (OddCharge.loss x i),Nat.zero_le (2^i)]
  have v := (a n le_rfl).trans (Nat.mul_le_mul_left n (Nat.pow_le_pow_right
    (by decide : 0<2) (show 2*odds x n+R≤n+2*R by have := p n le_rfl;omega)))
  unfold OddCharge.loss at v;omega

def bits (R n : ℕ) := 2*R+n.log2+1
theorem slack {R x y n k : ℕ} (_p : Regular R x n) (q : Regular R y n)
    (e : odds y n=odds x n+k) (l : y≤x+1) :
    run y n≤3^k*run x n+2^(bits R n) := by
  have u := upper q
  have v : 3^odds y n≤2^(n+2*R) := by
    apply le_trans _ (Nat.pow_le_pow_right (by decide : 0<2)
      (show 2*odds y n≤n+2*R by have := q n le_rfl;omega))
    rw [pow_mul];exact Nat.pow_le_pow_left (by decide) _
  have w := Nat.mul_le_mul_left (3^odds y n) l
  rw [Nat.mul_succ] at w
  have m := Nat.mul_le_mul_left (3^k) (ordered x n)
  unfold OddCharge.base top at u m
  rw [← mul_assoc,← pow_add,add_comm k,← e,mul_left_comm] at m
  have g : (n+1)*2^(n+2*R)≤2^n*2^(bits R n) := by
    rw [bits,← pow_add,show n+(2*R+n.log2+1)=n.log2+1+(n+2*R) by omega,pow_add 2 (n.log2+1) (n+2*R)]
    exact Nat.mul_le_mul_right _ (Nat.lt_log2_self (n:=n))
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos n)
  rw [mul_add];rw [Nat.succ_mul] at g;omega

def arm (x n : ℕ) : Arm := ⟨run x n,odds x n⟩
def size (R n : ℕ) := 4*R+n.log2+1

theorem matched {R x y n k : ℕ} (p : Regular R x n) (q : Regular R y n)
    (e : odds y n=odds x n+k) (l : y≤x+1) (t : x≤y+1) :
    ∃ s, Rep (arm x n) (arm y n) s ∧ GuardRankReal.small (size R n) s := by
  have a : k≤R := by have := p n le_rfl;have := q n le_rfl;omega
  have z := slack p q e l
  have g : 3^k*run x n≤run y n+2^(size R n) := by
    have j := Nat.mul_le_mul_left (3^k) (upper p)
    have b := ordered y n
    have v : 3^odds y n≤2^(n+2*R) := by
      apply le_trans _ (Nat.pow_le_pow_right (by decide : 0<2)
        (show 2*odds y n≤n+2*R by have := q n le_rfl;omega))
      rw [pow_mul];exact Nat.pow_le_pow_left (by decide) _
    have w := Nat.mul_le_mul_left (3^odds y n) t
    rw [Nat.mul_succ] at w
    unfold OddCharge.base top at j b
    rw [mul_add,← mul_assoc (3^k) (3^odds x n),← pow_add,add_comm k,← e,
      mul_left_comm (3^k) (2^n)] at j
    have c : 3^k≤2^(2*R) := by rw [pow_mul];exact
      (Nat.pow_le_pow_right (by decide) a).trans (Nat.pow_le_pow_left (by decide) _)
    have m : 2^(n+2*R)+3^k*(n*2^(n+2*R))≤2^n*2^(size R n) := by
      have f : 1+3^k*n ≤ 2^(2*R)*2^(n.log2+1) := by
        have := Nat.mul_le_mul c (show n+1≤2^(n.log2+1) from Nat.lt_log2_self)
        rw [Nat.mul_succ] at this;have pos := Nat.two_pow_pos (2*R);have y := Nat.pow_pos (by decide : 0<3) (n:=k);omega
      have d := Nat.mul_le_mul_right (2^(n+2*R)) f
      rw [add_mul,one_mul,mul_assoc (3^k),← pow_add,← pow_add,
        show 2*R+(n.log2+1)+(n+2*R)=n+size R n by unfold size;omega] at d
      rwa [← pow_add]
    apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos n)
    rw [mul_add];omega
  refine ⟨(k,(run y n:ℤ)-3^k*run x n),⟨e,by simp [arm]⟩,?_⟩
  have v : run y n≤3^k*run x n+4^(size R n) := z.trans
    (Nat.add_le_add_left ((Nat.pow_le_pow_left (by decide : 2≤4) _).trans
      (Nat.pow_le_pow_right (by decide) (show bits R n≤size R n by unfold bits size;omega))) _)
  have r : 3^k*run x n≤run y n+4^(size R n) :=
    g.trans (Nat.add_le_add_left (Nat.pow_le_pow_left (by decide) _) _)
  have u : (run y n:ℤ)≤3^k*run x n+4^(size R n) := by exact_mod_cast v
  have w : (3:ℤ)^k*run x n≤run y n+4^(size R n) := by exact_mod_cast r
  exact ⟨show k≤size R n by unfold size;omega,by dsimp;omega,by dsimp;omega⟩
#print axioms safe
#print axioms matched
end GuardRankNoise
