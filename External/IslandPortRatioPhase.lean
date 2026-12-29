-- Lean 4.30.0-rc2. X is the landing with fewer odd steps, on either side of the edge.
import IslandPortRatioWalk
namespace IslandPortRatioPhase
open IslandPortRatioWalk StripGatePixel Classical
def close (a b : ℕ) := a≤b+9 ∧ b≤a+9
def align (x y : ℕ) := ∃ a b, 2^a≤8 ∧ 2^b≤8 ∧ close (2^a*x) (2^b*y)

theorem alignOf {N x y p q : ℕ} (l : 4≤N) (a : N≤x) (b : x<4*N)
    (c : N≤y) (d : y≤2*N)
    (u : 2^p*x≤2^q*(y+1)+2^p) (v : 2^q*y≤2^p*(x+2)) : align x y := by
  rcases le_total p q with e|e
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le e
    rw [pow_add,mul_assoc,← mul_add_one] at u
    rw [pow_add,mul_assoc] at v
    have f := Nat.le_of_mul_le_mul_left u (Nat.two_pow_pos p)
    have g := Nat.le_of_mul_le_mul_left v (Nat.two_pow_pos p)
    have r : 2^k≤8 := by
      by_contra! h
      have := Nat.mul_le_mul h c
      omega
    refine ⟨0,k,by decide,r,?_⟩
    unfold close;rw [pow_zero,one_mul];rw [mul_add,mul_one] at f;omega
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le e
  rw [pow_add,mul_assoc,← mul_add] at u
  rw [pow_add,mul_assoc] at v
  have f := Nat.le_of_mul_le_mul_left u (Nat.two_pow_pos q)
  have g := Nat.le_of_mul_le_mul_left v (Nat.two_pow_pos q)
  have r : 2^k≤4 := by
    by_contra! h
    have := Nat.mul_le_mul (show 5≤2^k by omega) (by omega : N-1≤x-1)
    rw [Nat.mul_sub,Nat.mul_one,Nat.mul_sub,Nat.mul_one] at this;omega
  refine ⟨k,0,by omega,by decide,?_⟩
  unfold close;rw [pow_zero,one_mul];rw [mul_add] at g;omega

theorem transfer {s N z v i j q : ℕ} (l : 4≤N)
    (a : 2^s*N≤z) (b : z≤2^s*(2*N)) (c : 2^s*N≤v) (d : v≤2^s*(2*N))
    (p : 2^i*(3^q*z)≤2^j*v+2^i*(unit q*2^s))
    (r : 2^j*v≤2^i*(3^q*z)+2^i*(unit q*2^s)) :
    align (walk s q z) (v/2^s) := by
  obtain ⟨e,f⟩ := band (by omega) a b q
  have g : N≤v/2^s := (Nat.le_div_iff_mul_le (by positivity)).mpr (by rw [mul_comm];exact c)
  have h : v/2^s≤2*N := Nat.le_of_mul_le_mul_left ((Nat.mul_div_le v (2^s)).trans d) (by positivity)
  obtain ⟨u,w⟩ := box s q z
  have t : v≤2^s*(v/2^s+1) := by have := Nat.mod_add_div v (2^s);rw [mul_add,mul_one];have := Nat.mod_lt v (Nat.two_pow_pos s);omega
  apply alignOf (p:=i+shift q) (q:=j) l e f g h
  · apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos s)
    rw [pow_add]
    have k := ((Nat.mul_le_mul_left (2^i) u).trans p).trans (Nat.add_le_add_right
      (Nat.mul_le_mul_left _ t) _)
    unfold unit at k
    nlinarith only [k]
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos s)
  rw [pow_add]
  have k := ((Nat.mul_le_mul_left (2^j) (Nat.mul_div_le v (2^s))).trans r).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ w.le) _)
  unfold unit at k
  nlinarith only [k]

theorem phaseClose {h w i j z v a q s : ℕ}
    (u : phase h w z i a≤phase h w v j (a+q)+2)
    (l : phase h w v j (a+q)≤phase h w z i a+2)
    (c : 6*(3^a*2^(h+1-w))≤2^i*2^s) :
    2^i*(3^q*z)≤2^j*v+2^i*(unit q*2^s) ∧
    2^j*v≤2^i*(3^q*z)+2^i*(unit q*2^s) := by
  let D := 3^a*2^(h+1-w)
  have k : 3*(3^q*D)≤2^i*(unit q*2^s) := by
    have f := Nat.mul_le_mul (bounds q).2.le c
    change 3^q*(6*D) ≤ 2*unit q*(2^i*2^s) at f
    nlinarith only [f]
  have num {X Y W : ℕ} (p : 0<W) (x : X/W≤Y/W+2) : X≤Y+3*W := by
    have t := Nat.mod_add_div X W
    have r := Nat.mod_lt X p
    have g := Nat.mul_le_mul_left W x
    rw [mul_add] at g
    have := Nat.mul_div_le Y W
    omega
  have h1 : phase h w z i a=2^i*(3^q*z)/(3^q*D) := by
    rw [mul_left_comm, Nat.mul_div_mul_left _ _ (by positivity)]
    rfl
  have h2 : phase h w v j (a+q)=2^j*v/(3^q*D) := by
    rw [phase,pow_add,mul_comm (3^a),mul_assoc (3^q)]
  rw [h1,h2] at u l
  have e : 0<3^q*D := by unfold D;positivity
  exact ⟨(num e u).trans (Nat.add_le_add_left k _),(num e l).trans (Nat.add_le_add_left k _)⟩
#print axioms phaseClose
#print axioms transfer
end IslandPortRatioPhase
