-- Lean 4.30.0-rc2. Sharp inverse width at a first crossing.
import IslandLadderPort
namespace IslandPortWidth
open IslandRestart IslandLadder OddCharge GuardClockWall CrossScale Clock24
theorem suffix {x t u d A : ℕ} (b : u≤t) (g : ∀ i<t, ¬Hit d x i)
    (l : top x u≤3^odds x u*A) :
    top x t≤3^odds x t*(A+(t-u)*2^d) := by
  induction t,b using Nat.le_induction with
  | base => simpa using l
  | succ t v ih =>
    have a := ih (fun i p => g i (by omega))
    have b := g t (by omega)
    unfold Hit at b
    rw [odds,show t+1-u=t-u+1 by omega,Nat.succ_mul,← add_assoc,mul_add _ (A+_)]
    rcases update x t with ⟨e,w,_⟩|⟨e,w,_⟩
    · rw [e,Nat.add_zero (odds x t),w];omega
    rw [e,pow_succ',mul_assoc,mul_assoc,w];omega

theorem box {x h k d t : ℕ} (a : d+7*k≤h) (p : 0<k) (g : ¬Fail k h x)
    (b : 6*h≤2^k) (w : First (d+k) x t) :
    top x t≤3^odds x t*(x+(6*k+1)*2^(d+k)) := by
  obtain ⟨u,q,f⟩ := IslandLadderPort.ceiling g p a
  have r : u≤t := by
    by_contra! l
    exact f.2 _ l ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0<2)
      (show d≤d+k by omega))).trans w.1)
  have s : Good (6*k) (run x u) := fun z => g ⟨d,by omega,u,q,f,z⟩
  obtain ⟨v,m,l,_⟩ := advance f s
  have j : t≤v := by by_contra! z;exact w.2 _ z m.1
  apply (suffix r w.2 (IslandRestart.box f.2)).trans
  apply Nat.mul_le_mul_left
  have c := Nat.mul_le_mul_right (2^d) (q.trans b)
  rw [mul_comm (2^k),← pow_add] at c
  have := Nat.mul_le_mul_right (2^(d+k)) (show t-u≤6*k by omega)
  rw [Nat.succ_mul (6*k)]
  omega

theorem near {x z h k d t : ℕ} (a : d+7*k≤h) (p : 0<k) (g : ¬Fail k h x)
    (b : 6*h≤2^k) (w : First (d+k) x t) (v : First (d+k) z t)
    (e : run x t=run z t) : z≤x+(6*k+1)*2^(d+k) := by
  have q := box a p g b w
  unfold top at q
  rw [e,IslandRestart.same w v] at q
  exact Nat.le_of_mul_le_mul_left ((ordered z t).trans q) (by positivity)
#print axioms near
end IslandPortWidth
