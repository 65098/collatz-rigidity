-- Lean 4.30.0-rc2. First crossing of a multiplicative scale.
import GuardClockWall
namespace IslandRestart
open CrossScale Clock24 GateTest OddCharge PrimitiveRoots FloorUnion Classical
def Hit (d x t : ℕ) := 3^odds x t*2^d≤2^t
def First (d x t : ℕ) := Hit d x t ∧ ∀ i<t, ¬Hit d x i

theorem box {x t d : ℕ} (p : ∀ i<t, ¬Hit d x i) :
    top x t≤3^odds x t*(x+t*2^d) := by
  induction t with
  | zero => simp [top,run,odds]
  | succ t ih =>
    have a := ih (fun i h => p i (by omega))
    have b := p t (by omega)
    unfold Hit at b
    rw [odds,Nat.succ_mul,← add_assoc,mul_add _ (x+_)]
    rcases update x t with ⟨e,w,_⟩|⟨e,w,_⟩
    · rw [e,Nat.add_zero (odds x t),w];omega
    rw [e,pow_succ',mul_assoc,mul_assoc,w];omega

theorem out {d x t : ℕ} (p : First d x t) :
    2^d*run x t≤x+t*2^d := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by decide : 0<3) (n:=odds x t))
  rw [← mul_assoc]
  exact (Nat.mul_le_mul_right _ p.1).trans (box p.2)

theorem near {d x z t : ℕ} (p : First d x t)
    (e : run x t=run z t) (g : odds x t=odds z t) :
    z≤x+t*2^d := by
  have b := box p.2
  unfold top at b
  rw [e,g] at b
  exact Nat.le_of_mul_le_mul_left ((ordered z t).trans b) (by positivity)

theorem same {d x z t : ℕ} (p : First d x t) (q : First d z t) :
    odds x t=odds z t := by
  suffices ∀ a b, First d a t → First d b t → odds a t≤odds b t from
    le_antisymm (this _ _ p q) (this _ _ q p)
  intro a b r s
  cases t with
  | zero => simp [odds]
  | succ t =>
    have k := s.2 t (by omega)
    unfold Hit at k
    by_contra! v
    have o : odds b t+1≤odds a (t+1) := by rw [odds] at v;omega
    have j := (Nat.mul_le_mul_right (2^d) (Nat.pow_le_pow_right (by decide : 0<3) o)).trans r.1
    rw [pow_succ',mul_assoc,pow_succ] at j
    omega

def Lost (d T : ℕ) (P : ℕ → Prop) (x : ℕ) := ∃ t≤T, First d x t ∧ P (run x t)
theorem count (d T N Y : ℕ) (P : ℕ → Prop) (l : N+T*2^d≤2^d*Y) :
    tally (Lost d T P) N ≤ (T+1)*(T*2^d+1)*tally P Y := by
  apply sumCover _ _ (fun y x => ∃ t≤T, First d x t ∧ run x t=y)
  · rintro x u ⟨t,v,p,g⟩
    have a := out p
    have b := Nat.mul_le_mul_right (2^d) v
    exact ⟨_,Nat.lt_of_mul_lt_mul_left (by show 2^d*run x t<2^d*Y;omega),g,t,v,p,rfl⟩
  intro y _ _
  let m := T*2^d+1
  have h : 0<m := by unfold m;omega
  apply cover _ (fun j x => ∃ t≤T, First d x t ∧ run x t=y ∧ j=t*m+x%m)
  · rintro x _ ⟨t,v,p,e⟩
    have g := Nat.mul_le_mul_right m (Nat.lt_succ_of_le v)
    rw [Nat.succ_mul t] at g
    have := Nat.mod_lt x h
    exact ⟨_,by show t*m+x%m<T.succ*m;omega,t,v,p,e,rfl⟩
  rintro j _ x _ z _ ⟨t,v,p,e,a⟩ ⟨s,w,q,f,b⟩
  have u := Nat.mod_lt x h
  have r := Nat.mod_lt z h
  have i : t=s := by
    rcases lt_trichotomy t s with k|k|k
    · have g := Nat.mul_le_mul_right m k;rw [Nat.succ_mul] at g;omega
    · exact k
    have g := Nat.mul_le_mul_right m k;rw [Nat.succ_mul] at g;omega
  subst s
  have c := near p (e.trans f.symm) (same p q)
  have k := near q (f.trans e.symm) (same q p)
  have d1 : t*2^d<m := Nat.lt_succ_of_le (Nat.mul_le_mul_right _ v)
  have l1 := Nat.mod_add_div x m
  have l2 := Nat.mod_add_div z m
  rcases lt_trichotomy (x/m) (z/m) with g|g|g
  · have j1 := Nat.mul_le_mul_left m g;rw [Nat.mul_succ] at j1;omega
  · rw [g] at l1;omega
  have j1 := Nat.mul_le_mul_left m g;rw [Nat.mul_succ] at j1;omega
#print axioms count
end IslandRestart
