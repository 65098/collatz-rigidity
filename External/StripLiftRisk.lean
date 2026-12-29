-- Lean 4.30.0-rc2. A necessary congruence for a collision anywhere above one parent.
import StripPadic
namespace StripLiftRisk
open OddCharge CrossScale Clock24 IslandRestart StripPadic
def Risk (H i j x : ℕ) : Prop :=
  (i≠j ∨ odds x i≠odds (x+1) j) ∧ run x i ≡ run (x+1) j [MOD 2^(H-max i j)]

theorem small (x i : ℕ) : top x i < 3^odds x i*(x+2^i) := by
  induction i with
  | zero => simp [top,odds,run]
  | succ i ih =>
    have a : 2^i≤3^odds x i*2^i := Nat.le_mul_of_pos_left _ (by positivity)
    rcases update x i with ⟨e,w,_⟩|⟨e,w,_⟩
    · rw [w,odds,e,Nat.add_zero,pow_succ]
      exact ih.trans_le (Nat.mul_le_mul_left _ (by omega))
    rw [w,odds,e,pow_succ' 3,pow_succ 2,mul_assoc,mul_add,← mul_assoc _ (2^i) 2]
    rw [mul_add] at ih
    omega

theorem slope {H i : ℕ} (t x : ℕ) (a : i≤H) :
    run (x+2^H*t) i = run x i + 3^odds x i*(2^(H-i)*t) := by
  rw [show 2^H*t=2^i*(2^(H-i)*t) by rw [← mul_assoc,← pow_add,Nat.add_sub_of_le a]]
  exact (DeepFork.shadow _ _ _).2

theorem projection {H i j x t u : ℕ} (l : i<H) (r : j<H)
    (b : run x i ≠ run (x+1) j)
    (e : run (x+2^H*t) i=run (x+1+2^H*u) j) : Risk H i j x := by
  rw [slope _ _ l.le,slope _ _ r.le] at e
  constructor
  · by_contra! n
    obtain ⟨rfl,m⟩ := n
    have v : run (x+1) i < run x i+3^odds x i*(2^(H-i)) := by
      apply Nat.lt_of_mul_lt_mul_left (a:=2^i)
      rw [mul_add,show 2^i*(3^odds x i*2^(H-i))=3^odds x i*2^H by
        rw [mul_left_comm,← pow_add,Nat.add_sub_of_le l.le]]
      have z := small (x+1) i
      rw [← m] at z
      have w := Nat.pow_lt_pow_right (by decide : 1<2) l
      apply z.trans_le
      have d := Nat.mul_le_mul_left (3^odds x i) (show x+1+2^i≤x+2^H by omega)
      rw [mul_add _ x (2^H)] at d
      exact d.trans (Nat.add_le_add_right (ordered x i) _)
    have g : run x i < run (x+1) i+3^odds x i*2^(H-i) := by
      apply Nat.lt_of_mul_lt_mul_left (a:=2^i)
      rw [mul_add,show 2^i*(3^odds x i*2^(H-i))=3^odds x i*2^H by
        rw [mul_left_comm,← pow_add,Nat.add_sub_of_le l.le]]
      have o := ordered (x+1) i
      unfold base at o;rw [← m] at o
      have p := Nat.pow_le_pow_right (by decide : 0<2) l.le
      apply (small x i).trans_le
      have d := Nat.mul_le_mul_left (3^odds x i) (show x+2^i≤x+1+2^H by omega)
      rw [mul_add _ (x+1) (2^H)] at d
      exact d.trans (Nat.add_le_add_right o _)
    rw [← m,← mul_assoc,← mul_assoc] at e
    rcases lt_trichotomy t u with w|w|w
    · have h := Nat.mul_le_mul_left (3^odds x i*2^(H-i)) (show t+1≤u from w)
      rw [Nat.mul_succ] at h;omega
    · subst u;exact b (Nat.add_right_cancel e)
    have h := Nat.mul_le_mul_left (3^odds x i*2^(H-i)) (show u+1≤t from w)
    rw [Nat.mul_succ] at h;omega
  have f (a d t : ℕ) (v : d≤max i j) : 2^(H-max i j) ∣ 3^a*(2^(H-d)*t) :=
    dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 (by omega)) _) _
  unfold Nat.ModEq
  have w := congrArg (·%2^(H-max i j)) e
  simpa only [Nat.add_mod, Nat.mod_eq_zero_of_dvd (f (odds x i) i t (le_max_left _ _)),
    Nat.mod_eq_zero_of_dvd (f (odds (x+1) j) j u (le_max_right _ _)),Nat.add_zero,Nat.mod_mod] using w

theorem oddLe (x i : ℕ) : odds x i≤ i := by
  induction i with
  | zero => simp [odds]
  | succ i ih => rw [odds];omega

theorem distance {H i j x y : ℕ} (w : max i j≤H) (p : x<y)
    (a : Risk H i j x) (b : Risk H i j y) (e : x%2^max i j=y%2^max i j) :
    2^H≤8*(max i j+1)*(y-x) := by
  obtain ⟨t,u⟩ := (Nat.modEq_iff_dvd' p.le).mp e
  have z : 0<t := by by_contra! l;rw [show t=0 by omega,mul_zero] at u;omega
  have m : y=x+2^(max i j)*t := by omega
  have h := b.2
  rw [m,Nat.add_right_comm x _ 1,slope _ _ (le_max_left i j),slope _ _ (le_max_right i j)] at h
  have k := Nat.ModEq.sub (Nat.le_add_right _ _) (Nat.le_add_right _ _) h a.2
  rw [Nat.add_sub_cancel_left,Nat.add_sub_cancel_left] at k
  have l := spaced z (oddLe x i) (oddLe (x+1) j) a.1 k
  rw [u,mul_left_comm]
  simpa only [← pow_add,Nat.add_sub_of_le w] using Nat.mul_le_mul_left (2^(max i j)) l
#print axioms projection
#print axioms distance
end StripLiftRisk
