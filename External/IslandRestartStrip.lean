-- Lean 4.30.0-rc2. New lower bound for every Strip clock on retained shells.
import IslandRestartMass
import GuardArmStrip
namespace IslandRestartStrip
open IslandRestart IslandRestartMass IslandRestartClock CrossScale Clock24 GateTest
open GuardArmStrip GuardArmLayers GuardRunStack OddCharge Classical PrimitiveRoots WordCover

theorem track {h x i : ℕ} (a : 512≤h) (g : Track (h/8) x) (l : 5*i≤9*h) :
    i≤2*odds x i+h/32 ∧ 2*odds x i≤ i+h/32 := by
  have := g i (by omega)
  omega

theorem comparePow {s j : ℕ} (e : 3^s≤2^j) : 11*s≤7*j := by
  have v := Nat.pow_le_pow_left e 7
  rw [← pow_mul,← pow_mul,mul_comm s,pow_mul 3] at v
  have z := (Nat.pow_le_pow_left (by decide : 2^11≤(3:ℕ)^7) s).trans v
  rw [← pow_mul] at z
  have := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp z
  omega

theorem delay {h x T : ℕ} (a : 512≤h) (g : Track (h/8) x) (l : 2^h≤x)
    (v : run x T≤2) : 19*h≤8*T := by
  have u := (Nat.mul_le_mul_left (3^odds x T) l).trans ((ordered x T).trans
    (Nat.mul_le_mul_left _ v))
  rw [← pow_succ] at u
  have r : h≤T+1 := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    ((Nat.le_mul_of_pos_left _ (by positivity)).trans u)
  have p : 3^odds x T≤2^(T+1-h) := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos h)
    rwa [← pow_add,Nat.sub_add_cancel r]
  have := comparePow p
  by_cases e : 5*T≤9*h
  · have := track a g e;omega
  have := track (i:=9*h/5) a g (by omega)
  have b : odds x (9*h/5)≤odds x T := by
    have w := ChargeLanding.splitOdds x (9*h/5) (T-9*h/5)
    rw [Nat.add_sub_of_le (by omega : 9*h/5≤T)] at w
    omega
  omega

theorem stripTime {h x T L : ℕ} (a : 512≤h) (l : 2^h≤x)
    (g : ¬failure h x) (p : Strip T L x) : 19*h≤8*T :=
  delay a (not_not.mp fun n => g (.inl n)) l (p ⟨0,by omega⟩).1

theorem offset {h x t : ℕ} (a : 512≤h) (g : Track (h/8) x) (l : 5*t≤9*h) :
    top x t≤3^odds x t*(x+t*2^(h/2)) := by
  apply box
  intro i v e
  have := track (i:=i) a g (by omega)
  have w : h/2≤ i := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    ((Nat.le_mul_of_pos_left _ (by positivity)).trans e)
  have p : 3^odds x i≤2^(i-h/2) := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos (h/2))
    rw [← pow_add,Nat.sub_add_cancel w]
    exact e
  have := comparePow p
  omega
#print axioms stripTime
#print axioms offset

theorem floor {h x t : ℕ} (a : 512≤h) (g : Track (h/8) x) (l : 5*t≤9*h)
    (u : 2^h≤x) : 2^(h/2)≤run x t := by
  have q := track a g l
  have v := (Nat.mul_le_mul_left (3^odds x t) u).trans (ordered x t)
  unfold top at v
  by_contra! w
  have z := v.trans (Nat.mul_le_mul_left (2^t) w.le)
  rw [← pow_add] at z
  have r : h≤t+h/2 := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    ((Nat.le_mul_of_pos_left _ (by positivity)).trans z)
  have p : 3^odds x t≤2^(t+h/2-h) := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos h)
    rwa [← pow_add,Nat.sub_add_cancel r]
  have := comparePow p
  omega

theorem ratio {h x y t : ℕ} (a : 512≤h) (g : Track (h/8) x) (l : 5*t≤9*h)
    (u : 2^h≤y) (v : x≤y+1) (o : odds x t<odds y t) :
    2*run x t≤run y t := by
  have r : 4*h+2≤2^(h/2) := by
    suffices ∀ n : ℕ, 8≤n → 8*n+6≤2^n by have := this (h/2) (by omega);omega
    intro n z
    induction n,z using Nat.le_induction with
    | base => decide
    | succ n _ ih => rw [pow_succ];omega
  have m := Nat.mul_le_mul_right (2^(h/2)) (show 2*t+2≤2^(h/2) by omega)
  rw [← pow_add,add_mul,mul_assoc] at m
  have d := Nat.pow_le_pow_right (by decide : 0<2) (show h/2+h/2≤h by omega)
  have b := Nat.two_pow_pos (h/2)
  have j : 2*(x+t*2^(h/2))≤3*y := by omega
  have c := offset a g l
  have f := (Nat.mul_le_mul_right y (Nat.pow_le_pow_right (by decide : 0<3) o)).trans (ordered y t)
  rw [pow_succ',mul_assoc] at f
  have e := Nat.mul_le_mul_left (3^odds x t) j
  rw [mul_left_comm _ 2,mul_left_comm _ 3] at e
  unfold top at c f
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos t)
  rw [mul_left_comm _ 2]
  omega

theorem wide {h x t : ℕ} (a : 512≤h) (g : ¬failure h x) (l : 5*t≤9*h)
    (u : 2^h≤x) (o : odds x t≠odds (x+1) t) :
    run x t+2^(h/2)≤run (x+1) t ∨ run (x+1) t+2^(h/2)≤run x t := by
  have p : Track (h/8) x := not_not.mp fun z => g (.inl z)
  have q : Track (h/8) (x+1) := not_not.mp fun z => g (.inr z)
  rcases lt_or_gt_of_ne o with e|e
  · have := ratio a p l (by omega) (by omega) e
    have := floor a p l u;omega
  have := ratio a q l u (by omega) e
  have := floor a q l (by omega);omega

theorem retain (P : ℕ → ℕ → Prop) (s : ¬Summable (rate P)) :
    ¬Summable (rate (fun h x => P h x ∧ ¬failure h x)) := by
  intro e
  apply s
  apply Summable.of_nonneg_of_le (fun _ => by unfold rate;positivity) _ (paid.add e)
  intro h
  unfold rate
  rw [← add_div,← Nat.cast_add]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (GuardRunPack.split _ _ _)) (by positivity)
#print axioms wide
#print axioms retain
end IslandRestartStrip
