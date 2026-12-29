-- Lean 4.30.0-rc2. The joint later clock identifies the common depth from t-1 bits.
import GuardSourceMenu
import IslandPortLast
import StripLockGap
namespace GuardSourceGate
open Clock24 IslandRestart StripClock Classical
def Joint (D t x : ℕ) := ∃ i j, First D x i ∧ First D (x+1) j ∧ max i j=t

theorem prefixEq {x y m : ℕ} (p : x%2^m=y%2^m) (s : ℕ) (i : ℕ) (v : i≤m) :
    odds (x+s) i=odds (y+s) i := by
  have e (z : ℕ) : odds (z+s) i=odds (z%2^m+s) i := by
    have q := (SourceBranch.shadow v (z%2^m+s) (z/2^m)).1
    rwa [Nat.add_right_comm,Nat.mod_add_div] at q
  rw [e x,e y,p]

theorem one {x y D E t j : ℕ} (u : First D x (t+1)) (v : First E y j)
    (p : j≤t+1) (a : ∀ i≤t, odds x i=odds y i) : E≤D := by
  by_contra! l
  by_cases e : j≤t
  · apply u.2 j (by omega)
    unfold Hit;rw [a j e]
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0<2) l.le)).trans v.1
  have z : j=t+1 := by omega
  subst j
  have c := v.1
  have b := u.2 t (by omega)
  unfold Hit at c b
  have w := Nat.mul_le_mul
    (Nat.pow_le_pow_right (by decide : 0<3) (show odds x t≤odds y (t+1) by rw [a t le_rfl,odds];omega))
    (Nat.pow_le_pow_right (by decide : 0<2) l)
  rw [pow_succ 2 t] at c
  rw [pow_succ 2 D,← mul_assoc] at w
  exact b (Nat.le_of_mul_le_mul_right (w.trans c) (by decide))

theorem le {x y D E t : ℕ} (u : Joint D (t+1) x) (v : Joint E (t+1) y)
    (p : x%2^t=y%2^t) : E≤D := by
  obtain ⟨i,j,e,f,g⟩ := u
  obtain ⟨k,l,r,s,b⟩ := v
  rcases (show i=t+1 ∨ j=t+1 by omega) with rfl|rfl
  · exact one e r (by omega) (prefixEq p 0)
  exact one f s (by omega) (prefixEq p 1)

theorem time {x y D t i j : ℕ} (w : First D x i) (v : First D y j)
    (f : i≤t+1) (g : j≤t+1) (a : ∀ k≤t, odds x k=odds y k) : i=j := by
  rcases lt_trichotomy i j with l|l|l
  · apply False.elim;apply v.2 i l;unfold Hit;rw [← a i (by omega)];exact w.1
  · exact l
  apply False.elim;apply w.2 j l;unfold Hit;rw [a j (by omega)];exact v.1

theorem same {x y D E t : ℕ} (u : Joint D (t+1) x) (v : Joint E (t+1) y)
    (p : x%2^t=y%2^t) : D=E ∧ x%2^(t+1)=y%2^(t+1) := by
  have e := Nat.le_antisymm (le v u p.symm) (le u v p)
  subst E
  obtain ⟨i,j,a,b,c⟩ := u
  obtain ⟨k,l,f,g,w⟩ := v
  have h := time (t:=t) a f (by omega) (by omega) (prefixEq p 0)
  have q := time (t:=t) b g (by omega) (by omega) (prefixEq p 1)
  subst k;subst l
  refine ⟨rfl,?_⟩
  rcases (show i=t+1 ∨ j=t+1 by omega) with rfl|rfl
  · exact IslandPortLast.bit a f p
  exact IslandPortLast.right b g p

theorem eight {h H x y t : ℕ} (u : Joint (h/8) t x) (v : Joint (H/8) t y)
    (p : x%2^(t-1)=y%2^(t-1)) : h<H+8 := by
  cases t with
  | zero =>
    obtain ⟨i,j,a,_,g⟩ := u
    have := StripSigned.floor a;omega
  | succ t => have := (same u v p).1;omega
#print axioms same
#print axioms eight
end GuardSourceGate
