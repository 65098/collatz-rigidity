-- Lean 4.30.0-rc2. Absolute clock from a source tile and a terminal tile.
import StripLines
import IslandPortMean
namespace IslandPortAbsolute
open IslandPortStamp IslandPortCharge IslandRestart IslandPortCycle StripTiles
open IslandLadderLog StripClock StripNoise GuardClockReuse Clock24 CrossScale Real
open IslandPortMean IslandPortPhase

def Route (h n x y i : ℕ) := 2^h≤x ∧ x≤2^(h+1) ∧ i≤6*h ∧ ¬noise h x ∧
    Cell h (step h) (h-(n+step h)) ((h-n).sqrt^2) 0 y i x

theorem data {h n K x y i : ℕ} (p : Fits h n) (g : Route h n x y i)
    (o : step h≤K) (l : 7*K≤n) :
    Bin h x ∧ Bin n y ∧ Slot h (h-n) i ∧ Stamp K x y (-(i:ℤ)) (odds x i) := by
  obtain ⟨a,b,c,q,e⟩ := g
  have w := p.2.2
  have m : 0<step h := by unfold step;positivity
  have f := e.2.2.1
  have u := e.2.2.2
  simp only [add_zero,show h-(n+step h)+step h=h-n by omega] at f u
  have H : Slot h (h-n) i := place m e.2.1 q (by omega) f
  have r := IslandPortWidth.box (by omega : h-(n+step h)+7*step h≤h) m e.2.1 p.1.2 e.2.2.1
  simp only [add_zero,show h-(n+step h)+step h=h-n by omega] at r
  have z := OddCharge.ordered x i
  unfold OddCharge.top OddCharge.base at *
  rw [u] at r z
  have j : 2^n≤2*y := by
    have B := (Nat.mul_le_mul_left (3^odds x i) a).trans
      (z.trans (Nat.mul_le_mul_right y (IslandLadder.before f)))
    rw [show 2^h=2^(h-n)*2^n by rw [← pow_add,Nat.sub_add_cancel (by omega : n≤h)],← mul_assoc] at B
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<3^odds x i*2^(h-n))
    exact B.trans (le_of_eq (by ring))
  have G : 2^K≤2^n := Nat.pow_le_pow_right (by decide) (by omega)
  have E := p.1.2.trans (Nat.pow_le_pow_right (by decide) o)
  have R : (6*step h+1)*2^(h-n)*2^(3*K)≤x := by
    apply le_trans _ a
    apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right (2^(h-n))
      (show 6*step h+1≤2^K by omega))).trans
    rw [← pow_add,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have yp : 0<y := by have := Nat.two_pow_pos n;omega
  have xp : 0<x := (Nat.two_pow_pos h).trans_le a
  have t : |log ((2:ℝ)^i*y)-log ((3:ℝ)^odds x i*x)|≤1/(2:ℝ)^(3*K) := by
    have v := Nat.mul_le_mul_left (3^odds x i) R
    rw [← mul_assoc] at v
    have m1 : (3:ℝ)^odds x i*x≤2^i*y := by exact_mod_cast z
    have m2 : (2:ℝ)^i*y≤3^odds x i*x+3^odds x i*((6*step h+1:ℝ)*2^(h-n)) := by
      rw [← mul_add];exact_mod_cast r
    have m3 : (3:ℝ)^odds x i*((6*step h+1:ℝ)*2^(h-n))*2^(3*K)≤3^odds x i*x := by exact_mod_cast v
    exact IslandPortStamp.err (by positivity) (by positivity) (by positivity)
      (m3.trans m1) m3 (abs_le.mpr (by constructor <;> linarith))
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_pow] at t
  have j1 := Competition.oddsBound x i
  have vv : (odds x i:ℤ)≤2^K := by exact_mod_cast j1.trans (c.trans E)
  refine ⟨⟨by omega,by rw [pow_succ 2 (h+1)];have := Nat.two_pow_pos (h+1);omega⟩,⟨j,?_⟩,H,by rw [abs_of_nonneg (by positivity)];exact vv,?_⟩
  · have L := IslandRestart.out f
    rw [u] at L
    apply Nat.lt_of_mul_lt_mul_left (a:=2^(h-n))
    rw [← pow_add,← add_assoc,Nat.sub_add_cancel (by omega : n≤h),pow_add 2 h 2]
    rw [pow_succ] at b
    have j2 := Nat.mul_le_mul_right (2^(h-n)) (c.trans (E.trans G))
    rw [← pow_add,Nat.add_sub_of_le (by omega : n≤h)] at j2
    omega
  push_cast
  rw [abs_le] at t ⊢;constructor <;> linarith

theorem same {h n K x y i X Y I : ℕ} (p : Fits h n) (g : Route h n x y i)
    (f : Route h n X Y I) (o : step h≤K) (l : 7*K≤n) (b : 4≤K)
    (a : span h≤2*K) (e : tile h K x=tile h K X) (z : tile n K y=tile n K Y) :
    i=I ∧ odds x i=odds X I := by
  obtain ⟨A,B,m,⟨s,t⟩⟩ := data p g o l
  obtain ⟨C,D,M,⟨S,T⟩⟩ := data p f o l
  have w := p.2.2
  have c := logClose (by omega) A C e
  have d := logClose (by omega) B D z
  have u : Delta K 2 ((-(I:ℤ))-(-(i:ℤ))) ((odds X I:ℤ)-odds x i) := by
    constructor
    · have v : |(odds X I:ℤ)-odds x i|≤2*(2:ℤ)*2^K := by rw [abs_le] at s S ⊢;omega
      exact_mod_cast v
    rw [abs_le] at t T c d ⊢
    push_cast at t T ⊢
    rw [show (2:ℝ)*2/2^(3*K)=4*(1/2^(3*K):ℝ) by ring]
    constructor <;> linarith
  have r := Nat.pow_le_pow_right (by decide : 0<2) b
  have := StripClock.gap m M
  have := StripClock.gap M m
  have := IslandPortGap.gap u (by omega) (by omega)
  omega

theorem shortTag {h n x i j y z r : ℕ} (p : IslandPortMean.Good x (h-n) i j)
    (a : Fits h n)
    (e : Cell h (step h) (h-(n+step h)) r 0 y i x)
    (f : Cell h (step h) (h-(n+step h)) r 1 z j x)
    (v : ℕ) (l : (v:ℝ)≤z-factor (h-n) x i j*y+(6*step h+2:ℝ))
    (u : (z:ℝ)-factor (h-n) x i j*y+(6*step h+2:ℝ)<v+1) :
    v≤6*step h+2+385 ∧ 6*step h+2≤v+385 := by
  have w := a.2.2
  have t := f.2.2.1
  rw [show h-(n+step h)+step h=h-n by omega] at t
  have g := abs_le.mp (IslandPortMean.narrow p t)
  rw [show run x i=y from e.2.2.2,f.2.2.2] at g
  constructor
  · exact_mod_cast (by linarith : (v:ℝ)≤6*step h+2+385)
  have q : 6*step h+2<v+385+1 := by exact_mod_cast (by linarith : (6:ℝ)*step h+2<v+385+1)
  omega
#print axioms same
#print axioms shortTag
end IslandPortAbsolute
