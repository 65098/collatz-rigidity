import Clock24

namespace JointReturn
open Clock24 CrossScale

def state (i a b : Nat) : Nat × Nat × Nat :=
  match i with
  | 0 => (a,b,0)
  | j+1 =>
    let p := state j a b
    (p.1/2*(if p.2.1%2 = 0 then 1 else 3),T p.2.1,p.2.2+p.2.1%2)

theorem affine (i a b u : Nat) (h : 2^i ∣ a) :
    let p := state i a b
    run (a*u+b) i = p.1*u+p.2.1 ∧ odds (a*u+b) i = p.2.2 ∧
    (a/2^i) ∣ p.1 := by
  induction i with
  | zero => simp [state,run,odds]
  | succ j ih =>
    rw [Nat.pow_succ] at h
    obtain ⟨r,ar⟩ := h
    have h0 : 0 < 2^j := by exact Nat.pow_pos (by decide)
    have ha : a = 2^j*(2*r) := by rw [ar,Nat.mul_assoc]
    obtain ⟨x,y,z⟩ := ih (by exact ⟨_,ha⟩)
    rw [show a/2^j = 2*r by rw [ha,Nat.mul_div_cancel_left _ h0]] at z
    obtain ⟨k,hk⟩ := z
    have h2 : (state j a b).1 = 2*(r*k) := by rw [hk,Nat.mul_assoc]
    have h3 : (state j a b).1/2 = r*k := by omega
    have h4 : a/2^(j+1) = r := by
      rw [Nat.pow_succ,ar,Nat.mul_div_cancel_left _ (by omega)]
    simp only [state,run,odds,x,y,h3,h4]
    rw [h2, Nat.mul_assoc 2]
    unfold T
    have h5 : r ∣ r*k*3 := ⟨k*3,Nat.mul_assoc _ _ _⟩
    have h6 : r ∣ r*k*1 := ⟨k*1,Nat.mul_assoc _ _ _⟩
    split <;> split <;> first | omega | (refine ⟨?_,?_,?_⟩ <;> first | assumption | omega | (simp only [Nat.mul_one,Nat.mul_right_comm (r*k) 3 u]; omega))

set_option maxRecDepth 5000
set_option maxHeartbeats 1500000

theorem spec (i a b c d s u : Nat) (h : 2^i ∣ a) (e : state i a b = (c,d,s)) :
    run (a*u+b) i = c*u+d ∧ odds (a*u+b) i = s := by
  have z := affine i a b u h
  dsimp only at z
  rw [e] at z
  exact ⟨z.1,z.2.1⟩

def src (u : Nat) := 2^62*3^4*u+146449
def dst (u : Nat) := 16*3^28*u+1

theorem pair_clock (u : Nat) (odd : u%2=1) :
    run (src u) 60 = run (dst u) 2 ∧
    run (3*src u) 62 = run (3*dst u) 4 ∧
    odds (src u) 60 = odds (dst u) 2 + 24 ∧
    odds (3*src u) 62 = odds (3*dst u) 4 + 24 ∧
    run (dst u) 2 % 2 = 1 ∧ run (3*dst u) 4 % 2 = 1 ∧
    8 < run (dst u) 2 ∧ 8 < run (3*dst u) 4 := by
  have a := spec 60 (2^62*3^4) 146449 (4*3^29) 1 25 u (by decide) (by decide)
  have b := spec 2 (16*3^28) 1 (4*3^29) 1 1 u (by decide) (by decide)
  have c := spec 62 (3*(2^62*3^4)) (3*146449) (3^31) 2 26 u (by decide) (by decide)
  have d := spec 4 (3*(16*3^28)) 3 (3^31) 2 2 u (by decide) (by decide)
  unfold src dst
  rw [Nat.mul_add 3, Nat.mul_add 3, ← Nat.mul_assoc 3 _ u, ← Nat.mul_assoc 3 _ u,Nat.mul_one]
  rw [a.1,b.1,c.1,d.1,a.2,b.2,c.2,d.2]
  omega
#print axioms affine
#print axioms pair_clock
end JointReturn
