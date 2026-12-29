-- Lean 4.19.0, requires MobileLedger.two version + MobileOctaves.
import MobileLedger
import MobileOctaves
namespace MobileCount
open CrossScale Clock24 FloorVisits OddCharge LandingTile MobileOctaves
open Classical WordCover FloorUnion TripleAverage

def charge (R B x n : Nat) := bill (fun i => fee R B (run x i)) n

theorem short {B z x t R n K : Nat} (p : Landing B x z t) (l : t≤n)
    (r : 0<R) (h : charge R B x n ≤ K*R) :
    B*loss x t ≤ K*top x t := by
  have mono : charge R B x t ≤ charge R B x n := by
    induction n with
    | zero => rw [show t=0 by omega];omega
    | succ n ih =>
      by_cases b : t=n+1
      · rw [b];omega
      · exact Nat.le_trans (ih (by omega) (by unfold charge at *; rw [bill] at h; omega))
          (by unfold charge;rw [bill];omega)
  have a := Nat.le_trans (pay p R) (Nat.mul_le_mul_right _ (Nat.le_trans mono h))
  rw [Nat.mul_right_comm B R, Nat.mul_right_comm K R] at a
  exact Nat.le_of_mul_le_mul_right a r

def Lane (B N z q K t x : Nat) := Landing B x z t ∧ odds x t=q ∧
    B*loss x t ≤ K*top x t ∧ N≤x ∧ x<2*N

theorem interval {B N z q K t x y W : Nat} (p : Lane B N z q K t x)
    (u : Lane B N z q K t y) (size : K*(2*N)<B*W) :
    y < x+W := by
  have e := ForkCollision.lossEq y t
  have f := ForkCollision.lossEq x t
  have b : top y t=top x t := by unfold top; rw [u.1.1,p.1.1]
  rw [u.2.1,b] at e
  rw [p.2.1] at f
  have m := p.2.2.1
  have pos : 0<3^q := Nat.pow_pos (by decide)
  by_cases l : B≤K
  · have a := Nat.mul_le_mul_right (2*N) l
    have v := Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt a size)
    have := u.2.2.2.2
    omega
  have d := Nat.mul_le_mul_left (B-K) (show 3^q*y≤top x t by omega)
  rw [Nat.sub_mul,Nat.sub_mul,← f,Nat.mul_add B,Nat.mul_add K] at d
  rw [← f,Nat.mul_add] at m
  have a : B*(3^q*y) ≤ B*(3^q*x)+K*(3^q*y) := by omega
  rw [Nat.mul_left_comm B,Nat.mul_left_comm B,Nat.mul_left_comm K,← Nat.mul_add] at a
  have w := Nat.le_of_mul_le_mul_left a pos
  have v := Nat.mul_le_mul_left K (Nat.le_of_lt u.2.2.2.2)
  apply Nat.lt_of_mul_lt_mul_left (a:=B)
  rw [Nat.mul_add];omega

theorem laneBound (B N z q K t W : Nat) (size : K*(2*N)<B*W) :
    bill (fun i => bit (Lane B N z q K t (N+i))) N≤W := by
  by_cases e : ∃ i, Lane B N z q K t (N+i)
  · obtain ⟨j,g,l⟩ := FloorUnion.least e
    apply FloorUnion.cover _ (fun k i => i=j+k)
    · intro i _ p
      have := l i p
      have := interval g p size
      exact ⟨i-j,by omega,by omega⟩
    · intros;omega
  · have h (i : Nat) : ¬Lane B N z q K t (N+i) := fun r => e ⟨i,r⟩
    simp only [bit,if_neg (h _),Competition.empty,Nat.zero_le]

def slot (B N z q K a : Nat) :=
  fun x => Lane B N z q K (MobileLedger.clock (a*(3^q*N)) z) x

theorem chooseLane {B N z q K t x : Nat} (p : Lane B N z q K t x)
    (cap : 2*K≤B) (pos : 0<B) :
    slot B N z q K 1 x ∨ slot B N z q K 2 x := by
  have v := Nat.mul_le_mul_right (top x t) cap
  have m := Nat.mul_le_mul_left 2 p.2.2.1
  rw [Nat.mul_assoc 2 K] at v
  rw [Nat.mul_left_comm] at m
  have l := Nat.le_of_mul_le_mul_left (Nat.le_trans m v) pos
  have f := ForkCollision.lossEq x t
  rw [p.2.1] at f
  unfold top at l f
  rw [p.1.1] at l f
  have a := Nat.mul_le_mul_left (3^q) p.2.2.2.1
  have b := Nat.mul_lt_mul_of_pos_left p.2.2.2.2 (Nat.pow_pos (by decide : 0<3) (n:=q))
  rw [Nat.mul_left_comm (3^q) 2] at b
  by_cases g : 2^t*z<2*(3^q*N)
  · have u : hit (3^q*N) z t := by unfold hit;omega
    left;unfold slot;rw [Nat.one_mul,MobileLedger.canonical u];exact p
  · have u : hit (2*(3^q*N)) z t := by unfold hit;omega
    right;unfold slot;rw [MobileLedger.canonical u];exact p

def Listed (B n m : Nat) (z q : Nat → Nat) (x : Nat) :=
  ∃ j<m, ∃ t≤n, Landing B x (z j) t ∧ odds x t=q j

theorem many (B N R K n m W : Nat) (z q : Nat → Nat)
    (r : 0<R) (cap : 2*K≤B) (size : K*(2*N)<B*W) :
    K*R*bill (fun i => bit (Listed B n m z q (N+i))) N ≤
    bill (fun i => charge R B (N+i) n) N + K*R*(2*W*m) := by
  let f := fun j i => bit (slot B N (z j) (q j) K 1 (N+i)) +
    bit (slot B N (z j) (q j) K 2 (N+i))
  have cost (l : Nat) : bill (fun j => bill (f j) N) l ≤ 2*W*l := by
    induction l with
    | zero => simp [bill]
    | succ l ih =>
      rw [bill,Nat.mul_succ]
      apply Nat.add_le_add ih
      unfold f slot
      rw [TripleAverage.add, Nat.two_mul W]
      exact Nat.add_le_add (laneBound _ _ _ _ _ _ _ size) (laneBound _ _ _ _ _ _ _ size)
  have u := cost m
  rw [TripleAverage.swap f] at u
  apply Nat.le_trans _ (Nat.add_le_add_left (Nat.mul_le_mul_left (K*R) u) _)
  rw [← TripleAverage.scale,← TripleAverage.scale,← TripleAverage.add]
  apply HubVariance.mono
  intro i l
  by_cases e : Listed B n m z q (N+i)
  · rw [bit,if_pos e,Nat.mul_one]
    by_cases h : charge R B (N+i) n ≤ K*R
    · obtain ⟨j,a,t,b,p,o⟩ := e
      have w : Lane B N (z j) (q j) K t (N+i) :=
        ⟨p,o,short p b r h,by omega,by omega⟩
      have s : 0<B := by by_cases g : B=0; · rw [g,Nat.zero_mul] at size;omega
                         omega
      have y : 1 ≤ f j i := by
        unfold f
        rcases chooseLane w cap s with a|a
        · simp [bit,a]
        · simp [bit,a]
      have aux (k : Nat) (v : j<k) : 1 ≤ bill (fun j => f j i) k := by
        induction k with
        | zero => omega
        | succ k ih =>
          rw [bill]
          by_cases e : j=k
          · subst j;omega
          · have := ih (by omega);omega
      have := Nat.mul_le_mul_left (K*R) (aux m a)
      rw [Nat.mul_one] at this
      omega
    · omega
  · simp [bit,e]

def Thin (B N R K n M : Nat) : Prop := 0<R ∧ 2*K≤B ∧ ∃ (z q : Nat → Nat) (m W : Nat),
  K*(2*N)<B*W ∧ 2*(2*W*m)≤M ∧
  M ≤ bill (fun i => bit (Listed B n m z q (N+i))) N

-- Adaptive lists are allowed at each threshold, no common trajectory ensemble needed.
theorem few (N R K n M L : Nat) :
    K*R*M*bill (fun j => bit (Thin (2^j) N R K n M)) L ≤
    2*((2*R+L)*n*N) := by
  let f := fun i j => charge R (2^j) (N+i) n
  have cost (k : Nat) : bill (fun i => bill (f i) L) k ≤ (2*R+L)*n*k := by
    induction k with
    | zero => simp [bill]
    | succ k ih =>
      rw [bill,Nat.mul_succ]
      exact Nat.add_le_add ih (aggregate R (N+k) n L)
  have a := cost N
  rw [TripleAverage.swap f] at a
  apply Nat.le_trans _ (Nat.mul_le_mul_left 2 a)
  rw [← TripleAverage.scale,← TripleAverage.scale]
  apply HubVariance.mono
  intro j _
  by_cases h : Thin (2^j) N R K n M
  · rw [bit,if_pos h,Nat.mul_one]
    obtain ⟨r,c,z,q,m,W,s,u,l⟩ := h
    have t := Nat.le_trans (Nat.mul_le_mul_left (K*R) l) (many _ _ _ _ _ _ _ _ _ r c s)
    have b := Nat.mul_le_mul_left (K*R) u
    rw [Nat.mul_left_comm (K*R) 2] at b
    unfold f
    omega
  · simp [bit,h]
#print axioms many
#print axioms few
end MobileCount
