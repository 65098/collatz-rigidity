-- Lean 4.30.0-rc2. An explicit interval with many more depths than the original lower gap.
import StripManyMass
namespace StripScale
open StripSigned StripClock IslandLadderLog StripNoise
noncomputable section

def base (h : ℕ) := 2^(3*h.log2/8)
def size (h g : ℕ) := 24*g+base h

theorem high {h : ℕ} (p : 6144≤h.log2) : 2^128≤h := by
  have u : h≠0 := by rintro rfl;exact (by decide : ¬6144≤Nat.log2 0) p
  exact (Nat.le_log2 u).mp (by omega)

theorem fits {h i g : ℕ} (p : 6144≤h.log2) (a : K i<g) (s : h/2≤ i)
    (t : i≤6*(h/8+step h)) (w : g≤span h) :
    i+size h g≤h ∧ 32*radius (size h g)≤g ∧
    6*(size h g/24)+17*g≤size h g ∧ 16*(h+1)^2≤(size h g+1)^6 := by
  let e := h.log2
  let j := e/48
  let n := size h g
  have v := high p
  have u := StripSpan.small v
  have z : 2^e≤h := Nat.log2_self_le (by omega)
  have y : h+1≤2^(e+1) := Nat.lt_log2_self (n:=h)
  have r : e≤ i.log2+1 := by
    have o := Nat.lt_log2_self (n:=i)
    have m : h<2^(i.log2+1+1) := by rw [pow_succ];omega
    have := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (z.trans_lt m)
    omega
  have pe : 6144≤e := p
  have c : 128≤j := by unfold j;omega
  have l : 2^24*(e+1)≤2^j := by
    have b := StripSpan.cubic j c
    have o : j+1≤(j+1)^3 := by simpa using Nat.pow_le_pow_right (show 0<j+1 by omega) (by decide : 1≤3)
    have m : e≤48*j+47 := by unfold j;omega
    omega
  have h1 : 2^(i.log2/5)<g := by simpa only [K,ActiveWalk.window,one_mul] using a
  have h2 : 2^j≤g := (Nat.pow_le_pow_right (by decide : 0<2)
    (show j≤ i.log2/5 by unfold j;omega)).trans h1.le
  have h3 : base h*2^j≤g^2 := by
    change 2^(3*e/8)*2^j≤_
    rw [← pow_add]
    apply le_trans _ (Nat.pow_le_pow_left h1.le 2)
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by unfold j;omega)
  have h4 : 128*base h≤h := by
    change 2^7*2^(3*e/8)≤_
    rw [← pow_add]
    exact (Nat.pow_le_pow_right (by decide) (by omega : 7+3*e/8≤e)).trans z
  have inside : i+n≤h := by unfold n size;omega
  have nl : n.log2≤e := (Nat.le_log2 (by omega : h≠0)).mpr
    ((Nat.log2_self_le (show n≠0 by unfold n size;omega)).trans (by omega))
  have f : 2^18*((n+1)*(n.log2+1))≤g^2 := by
    have x1 := Nat.mul_le_mul_left g (l.trans h2)
    have x2 := (Nat.mul_le_mul_left (base h) l).trans h3
    have hn : n+1≤25*g+base h := by unfold n size;omega
    have z1 := Nat.mul_le_mul hn (show n.log2+1≤e+1 by omega)
    rw [add_mul (25*g),mul_assoc 25] at z1
    rw [← mul_assoc,mul_comm _ (2^24),mul_assoc,← pow_two] at x1
    rw [← mul_assoc,mul_comm _ (2^24),mul_assoc] at x2
    omega
  have g0 : 0<(n+1)*(n.log2+1) := by positivity
  have r1 := Nat.sqrt_le' ((n+1)*(n.log2+1))
  have r2 : 1≤((n+1)*(n.log2+1)).sqrt := Nat.sqrt_le_sqrt g0
  have r3 : 448*((n+1)*(n.log2+1)).sqrt≤g := by
    by_contra! o
    have o1 := Nat.pow_lt_pow_left o (by decide : (2:ℕ)≠0)
    rw [mul_pow] at o1;omega
  refine ⟨inside,?_,?_,?_⟩
  · change 32*radius n≤g;unfold radius;omega
  · unfold size;omega
  · apply (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left y 2)).trans
    apply le_trans _ (Nat.pow_le_pow_left (show 2^(3*e/8)≤size h g+1 by
      unfold size base e;omega) 6)
    change 2^4*(2^(e+1))^2 ≤ (2^(3*e/8))^6
    rw [← pow_mul,← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
#print axioms fits
end
end StripScale
