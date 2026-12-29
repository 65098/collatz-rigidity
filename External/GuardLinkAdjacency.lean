-- Lean 4.30.0-rc2. Remove the timing factor by back-projecting a ternary key.
import GuardLinkTwinKeys
namespace GuardLinkAdjacency
open GuardLinkTernary GuardLinkRestart GuardLinkTwinKeys GuardDualTable StripTriStamp
open CrossScale Clock24 IslandRestart OddCharge Finset Classical
noncomputable section
theorem third {d x t : ℕ} (p : clear d x t) :
    3*top x t ≤ 3^odds x t*(3*x+odds x t*2^d) := by
  induction t with
  | zero => simp [top,run,odds]
  | succ t ih =>
    have a := ih (fun i h => p i (by omega))
    have b := p t (by omega)
    unfold Hit at b
    rw [odds]
    rcases update x t with ⟨e,w,_⟩|⟨e,w,_⟩
    · rw [e,Nat.add_zero (odds x t),w];exact a
    rw [e,pow_succ',w]
    linarith only [a,b]
def point (z m s : ℕ) (u : ℕ × ℕ) :=
  let t := u.1
  let w := u.2
  let r := m-t
  let b := odds w r
  let state := w+2^r*((z-run w r)/3^b)
  2^t*state/3^(s-b)
theorem recoverPoint {x m t z s : ℕ} (u : t≤m) (r : run x m=z) (o : odds x m=s) :
    point z m s (t,key x m t)=top x t/3^odds x t := by
  have a := DeepFork.shadow (key x m t) (run x t/2^(m-t)) (m-t)
  have b := ChargeLanding.splitOdds x t (m-t)
  unfold key at *
  rw [Nat.mod_add_div] at a
  rw [Nat.add_sub_of_le u,o,a.1] at b
  have c := a.2
  rw [←shifted,Nat.add_sub_of_le u,r] at c
  unfold point
  dsimp only
  rw [show s-odds (run x t%2^(m-t)) (m-t)=odds x t by omega,c,Nat.add_sub_cancel_left,
    Nat.mul_div_cancel_left _ (by positivity),Nat.mod_add_div]
  rfl
def width (n d : ℕ) := 3*(n+2)^6*2^d
def bucket (n d z m s c : ℕ) (u : ℕ × ℕ) := (point z m s u-c)/width n d
theorem close {x c m t z s d n : ℕ} (u : t≤m) (r : run (x+c) m=z) (o : odds (x+c) m=s)
    (p : clear d (x+c) t) (v : m≤cap n) :
    x≤point z m s (t,key (x+c) m t)-c ∧
    point z m s (t,key (x+c) m t)-c≤x+width n d := by
  rw [recoverPoint u r o]
  have l := (Nat.le_div_iff_mul_le (show 0<3^odds (x+c) t by positivity)).mpr
    (show (x+c)*3^odds (x+c) t≤top (x+c) t by rw [mul_comm];exact ordered ..)
  have e := (ForestGateFiber.oddCount (x+c) t).trans (u.trans v)
  have a : odds (x+c) t*2^d≤3*width n d := by
    apply Nat.le_trans (Nat.mul_le_mul_right _ e)
    unfold cap width
    ring_nf
    omega
  have b := Nat.mul_le_mul_left (3^odds (x+c) t) a
  have h : top (x+c) t≤3^odds (x+c) t*(x+c+width n d) := by linarith only [third p,b]
  have := Nat.div_le_of_le_mul h
  omega
#print axioms close
end
end GuardLinkAdjacency
