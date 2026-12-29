-- Lean 4.30.0-rc2. Direct charging at every record, not a product of losses.
import IslandRestartMass
import GuardArmStrip
namespace IslandLadder
open IslandRestart IslandRestartClock GuardClockWall GuardClockTail Clock24 CrossScale
open ChargeLanding GuardArmStrip OddCharge

theorem compose {d k x t i : ℕ} :
    Hit (d+k) x (t+i) ↔
    3^odds x t*2^d * (3^odds (run x t) i*2^k)≤2^t*2^i := by
  unfold Hit
  rw [splitOdds,pow_add,pow_add,pow_add,mul_mul_mul_comm (3^_)]
  
theorem before {d x t : ℕ} (f : First d x t) :
    2^t≤2*(3^odds x t*2^d) := by
  cases t with
  | zero => simp [odds]; have := Nat.two_pow_pos d;omega
  | succ t =>
    have u := f.2 t (by omega)
    unfold Hit at u
    have w := Nat.mul_le_mul_right (2^d) (Nat.pow_le_pow_right (by decide : 0<3)
      (show odds x t≤odds x (t+1) by rw [odds];omega))
    rw [pow_succ];omega

theorem advance {d x t k : ℕ} (f : First d x t) (g : Good (6*k) (run x t)) :
    ∃ u, First (d+k) x u ∧ u≤t+6*k ∧ 500*u+2400≥500*t+2310*k := by
  have b := fast (normal le_rfl (by omega) g)
  have c : Hit (d+k) x (t+6*k) := compose.mpr (Nat.mul_le_mul f.1 b)
  obtain ⟨u,v,m⟩ := FloorUnion.least (P:=Hit (d+k) x) ⟨_,c⟩
  have q := m _ c
  refine ⟨u,⟨v,fun i l w => (not_le_of_gt l) (m _ w)⟩,q,?_⟩
  have r : t≤u := by
    by_contra! z
    apply f.2 u z
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0<2)
      (show d≤d+k by omega))).trans v
  let i := u-t
  have e : t+i=u := by unfold i;omega
  have l : i≤6*k := by omega
  have w := compose.mp (show Hit (d+k) x (t+i) by rwa [e])
  have j : 3^odds (run x t) i*2^k≤2^(i+1) := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<3^odds x t*2^d)
    apply w.trans
    rw [pow_succ',← mul_assoc,mul_comm _ 2]
    exact Nat.mul_le_mul_right _ (before f)
  have z := Nat.pow_le_pow_left j 12
  rw [mul_pow,← pow_mul,← pow_mul,← pow_mul,mul_comm (odds _ _),pow_mul 3] at z
  have a := (Nat.mul_le_mul_right (2^(k*12))
    (Nat.pow_le_pow_left (by decide : 2^19≤3^12) (odds (run x t) i))).trans z
  rw [← pow_mul,← pow_add] at a
  have := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp a
  have s : i≤2*odds (run x t) i+6*k/128 := by
    by_contra! n
    exact g ⟨i,l,.inr n⟩
  omega

def Fail (k h x : ℕ) := ∃ d, d+6*k≤h ∧
  Lost d (6*h) (fun y => breach (6*k) y (6*k)) x

set_option maxRecDepth 8192 in
theorem ladder {k h x : ℕ} (g : ¬Fail k h x) (n : ℕ) (l : n*k+6*k≤h) :
    ∃ u, First (n*k) x u ∧ u≤6*(n*k) ∧ 500*u+2400*n≥2310*(n*k) := by
  induction n with
  | zero => exact ⟨0,by simp [First,Hit,odds],by simp,by simp⟩
  | succ n ih =>
    rw [Nat.succ_mul] at l ⊢
    obtain ⟨t,f,q,w⟩ := ih (by omega)
    have b : Good (6*k) (run x t) := by
      intro p
      exact g ⟨n*k,by omega,t,by omega,f,p⟩
    obtain ⟨u,v,r,s⟩ := advance f b
    exact ⟨u,v,by omega,by omega⟩

theorem low {x h T d : ℕ} (l : 2^h≤x) (v : run x T≤2) (a : d+1≤h) :
    Hit d x T := by
  have r := (Nat.mul_le_mul_left (3^odds x T) l).trans
    ((ordered x T).trans (Nat.mul_le_mul_left _ v))
  have e := (Nat.mul_le_mul_left (3^odds x T)
    (Nat.pow_le_pow_right (by decide : 0<2) a)).trans r
  rw [pow_succ,← mul_assoc] at e
  exact Nat.le_of_mul_le_mul_right e (by decide)

theorem late {x T L h : ℕ} (a : 2^24≤h) (l : 2^h≤x)
    (g : ¬Fail (h/2048) h x) (p : Strip T L x) : 23*h<5*T := by
  obtain ⟨u,f,_,w⟩ := ladder g 2042 (by omega)
  have y := low l (show run x T≤2 from (p ⟨0,by omega⟩).1)
    (show 2042*(h/2048)+1≤h by omega)
  have r : u≤T := by by_contra! z;exact f.2 T z y
  omega
#print axioms late
end IslandLadder
