-- Lean 4.30.0-rc2. Determine the sign of the odd-count discrepancy at the later clock.
import StripActive
namespace StripSigned
open StripActive StripPull IslandRestart IslandLadder IslandLadderLog
open CrossScale Clock24 ChargeLanding StripClockCost
noncomputable section

def K (t : ℕ) := ActiveWalk.window 5 1 t
def Safe (h x : ℕ) := ¬occurred K 0 h x ∧ ¬occurred K 1 h x

theorem paid (j : ℕ) : Summable (GuardRunStack.rate (occurred K j)) :=
  power (by decide : 4*1<5) j

theorem earlier {h x D t : ℕ} (p : 2^128≤h) (g : ¬badAt h x)
    (e : First D x t) (m : D=h/8) : t+6*step h≤h := by
  let k := IslandLadderLog.step h
  have v := StripSpan.small p
  have y : 0<k := by unfold k IslandLadderLog.step;positivity
  change ¬Fail k h x at g
  change t+6*k≤h
  have l : 100*k≤h := by unfold k;omega
  obtain ⟨u,q,r⟩ := StripClock.march g (by simp [First,Hit,odds] : First 0 x 0)
    (by omega) (D/k+1) (by
      rw [Nat.succ_mul (D/k) k];have := Nat.div_mul_le_self D k;omega)
  have d : D≤0+(D/k+1)*k := by
    have := Nat.mod_add_div D k;have := Nat.mod_lt D y
    rw [Nat.succ_mul (D/k) k,mul_comm (D/k)];omega
  have := StripClock.first_le e q d
  rw [Nat.succ_mul (D/k) k] at r
  have := Nat.div_mul_le_self D k;omega

theorem floor {D x t : ℕ} (p : First D x t) : D≤t := by
  exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    ((Nat.le_mul_of_pos_left _ (by positivity : 0<3^odds x t)).trans p.1)

theorem baseGap {k h x X D i j : ℕ} (k0 : 0<k) (f : ¬Fail k h x)
    (l : i≤j) (e : First D x i) (w : First D X j) (p : j+6*k≤h) :
    odds x j≤odds X j+6*k+1 := by
  classical
  let S := (Finset.range (j+1)).filter (fun d => ∃ u≤j, First d x u)
  have M : D∈S := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by have := floor e;omega),i,l,e⟩
  let d := S.max' ⟨D,M⟩
  obtain ⟨r,u,b,a⟩ := Finset.mem_filter.mp (S.max'_mem ⟨D,M⟩)
  have v : D≤d := Finset.le_max' _ _ M
  have t : d≤j := Nat.le_of_lt_succ (Finset.mem_range.mp r)
  have o : GuardClockWall.Good (6*k) (run x u) :=
    fun z => f ⟨d,by omega,u,by omega,a,z⟩
  obtain ⟨n,y,s,_⟩ := advance a o
  have z : j≤u+6*k := by
    by_contra! l
    have m : d+k∈S := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by have := floor y;omega),n,by omega,y⟩
    have q : d+k≤d := Finset.le_max' _ _ m
    omega
  have A : 3^odds x u*2^D ≤ 2^j :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0<2) v)).trans
      (a.1.trans (Nat.pow_le_pow_right (by decide) b))
  have R := A.trans (before w)
  have r1 : odds x u≤odds X j+1 := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1<3)).mp
    apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos D)
    rw [pow_succ',mul_assoc];omega
  have U := splitOdds x u (j-u)
  rw [Nat.add_sub_of_le b] at U
  have := Competition.oddsBound (run x u) (j-u)
  omega

set_option maxRecDepth 8192 in
set_option exponentiation.threshold 1200 in
theorem threshold {h t : ℕ} (p : 2^1024≤h) (g : h/8≤t) :
    6*step h+1≤K t := by
  have a : 2^1021≤t := by omega
  have b : 1021≤t.log2 := (Nat.le_log2 (by omega : t≠0)).mpr a
  have c := StripSpan.cubic (t.log2/5) (by omega)
  have r : h.log2≤t.log2+3 := by
    have y := Nat.lt_log2_self (n:=t)
    have u : h<2^(t.log2+1+3) := by rw [pow_add];omega
    have := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
      ((Nat.log2_self_le (by omega : h≠0)).trans_lt u)
    omega
  have y : t.log2/5+1 ≤ (t.log2/5+1)^3 := by
    simpa using Nat.pow_le_pow_right (Nat.succ_pos (t.log2/5)) (by decide : 1≤3)
  clear p a g
  unfold K ActiveWalk.window IslandLadderLog.step
  rw [one_mul]
  exact (show 6*(32768*(h.log2+1))+1≤2^40*(t.log2/5+1)^3 by omega).trans c

set_option exponentiation.threshold 1200 in
theorem signed {h x X i d a b y z : ℕ} (p : 2^1024≤h)
    (r : Link (h/8) i d a b x X y z) (v : x+1=X ∨ X+1=x)
    (m : keep h (min x X)) (g : Safe h (min x X)) :
    odds y d+K (i+d)<b := by
  have t : 2^128≤h := by omega
  have f : ¬badAt h x ∧ ¬badAt h X := by
    have q : ¬badAt h (min x X) ∧ ¬badAt h (min x X+1) :=
      ⟨fun b => m.1.2 (.inl b),fun b => m.1.2 (.inr b)⟩
    rcases v with rfl|rfl <;> simp at q <;> tauto
  have j := earlier t f.2 r.firstR rfl
  have w := baseGap (by unfold IslandLadderLog.step;positivity : 0<step h)
    f.1 (by omega) r.firstL r.firstR j
  have u := threshold p (floor r.firstR)
  have l : AdjacentSmall.diff (min x X) := fun e => m.1.1.2.2 (e.mp m.1.1.2.1)
  have e := splitOdds x i d
  rw [r.oddL,r.left] at e
  have o := r.oddR
  rcases v with rfl|rfl
  · simp at l g
    have h1 := large l (by omega : i+d≤h) r.firstR g.2
    unfold AdjacentSmall.gap at h1
    omega
  · simp at l g
    have h1 := large l (by omega : i+d≤h) (by simpa using r.firstR :
      First (h/8) (X+0) (i+d)) g.1
    unfold AdjacentSmall.gap at h1
    omega

theorem signResidue {d b y z Y Z : ℕ} (m : StripIntercept.sameLine d b y z Y Z) :
    odds y d = odds Y d := by
  have f (x : ℕ) : odds x d=odds (x%2^d) d := by
    have w := (DeepFork.shadow (x%2^d) (x/2^d) d).1
    rwa [Nat.mod_add_div] at w
  rw [f y,f Y,StripIntercept.rigid m]

theorem collapse {d b y z Y Z : ℕ} (m : StripIntercept.sameLine d b y z Y Z)
    (s : odds y d≤b) :
    (z:ℤ)-Z=3^(b-odds y d)*((run y d:ℤ)-run Y d) := by
  have o := signResidue m
  have r := StripIntercept.rigid m
  have f (x : ℕ) : offset x d=offset (x%2^d) d := by
    have g := DeepFork.shadow (x%2^d) (x/2^d) d
    rw [Nat.mod_add_div] at g
    have t := affine (y:=run x d) rfl g.1
    rw [g.2] at t
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at t
    have h := affine (y:=run (x%2^d) d) (s:=odds (x%2^d) d) rfl rfl
    have j : ((x%2^d:ℕ):ℤ)+2^d*((x/2^d:ℕ):ℤ)=x := by exact_mod_cast Nat.mod_add_div x (2^d)
    linarith only [t,h,congrArg (fun a : ℤ => (3:ℤ)^odds (x%2^d) d*a) j]
  have a := affine (y:=run y d) (s:=odds y d) rfl rfl
  have c := affine (y:=run Y d) rfl o.symm
  rw [f y,r,← f Y] at a
  have J : (2:ℤ)^d*((run y d:ℤ)-run Y d) = 3^odds y d*((y:ℤ)-Y) := by linarith
  have B := congrArg (fun i : ℤ => 3^(b-odds y d)*i) J
  dsimp at B
  rw [← mul_assoc ((3:ℤ)^(b-odds y d)) ((3:ℤ)^odds y d),← pow_add,Nat.sub_add_cancel s] at B
  have e := line m
  unfold intercept at e
  apply mul_left_cancel₀ (by positivity : (2:ℤ)^d≠0)
  linarith only [e,B]

#print axioms signed
#print axioms collapse
end
end StripSigned
