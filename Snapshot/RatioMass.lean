import LandingSpread
namespace RatioMass
open OddCharge LandingSpread Clock24 CrossScale

def hits (f : Nat → Bool) (n : Nat) := bill (fun i => if f i then 1 else 0) n

theorem span (f : Nat → Bool) (n : Nat) (p : 0 < hits f n) :
    ∃ i j, i ≤ j ∧ j < n ∧ f i = true ∧ f j = true ∧ hits f n ≤ j-i+1 := by
  induction n with
  | zero => simp [hits,bill] at p
  | succ n ih =>
    have e : hits f (n+1) = hits f n + (if f n then 1 else 0) := rfl
    by_cases h : f n = true
    · simp [h] at e
      by_cases r : 0 < hits f n
      · obtain ⟨i,j,a,b,c,_,g⟩ := ih r
        exact ⟨i,n,by omega,by omega,c,h,by omega⟩
      · exact ⟨n,n,by omega,by omega,h,h,by omega⟩
    · simp [h] at e
      obtain ⟨i,j,a,b,c,d,g⟩ := ih (by omega)
      exact ⟨i,j,a,by omega,c,d,by omega⟩

theorem rows (f : Nat → Bool) (t : Nat → Nat) (n H B m : Nat)
    (lim : ∀ i < n, f i = true → t i < m)
    (width : ∀ i j, i ≤ j → j < n → f i = true → f j = true → t i = t j → H*(j-i) ≤ B) :
    H*hits f n ≤ m*(H+B) := by
  induction m generalizing f with
  | zero =>
    by_cases r : 0 < hits f n
    · obtain ⟨i,j,a,b,c,d,g⟩ := span f n r
      have := lim j b d
      omega
    · rw [show hits f n = 0 by omega,Nat.mul_zero];omega
  | succ m ih =>
    let u := fun i => f i && decide (t i < m)
    let v := fun i => f i && decide (t i = m)
    have split : ∀ k ≤ n, hits f k = hits u k + hits v k := by
      intro k
      induction k with
      | zero => intro; rfl
      | succ k hk =>
        intro pk
        have prev := hk (by omega)
        unfold hits at *
        rw [bill,bill,bill,prev]
        by_cases e : f k = true
        · have l := lim k pk e
          by_cases a : t k = m
          · simp [u,v,e,a,Nat.add_assoc]
          · simp [u,v,e,a,show t k < m by omega];omega
        · simp [u,v,e]
    have a := ih u (by intro i p e; simp [u] at e; exact e.2)
      (by
        intro i j p q fi fj
        simp [u] at fi fj
        exact width i j p q fi.1 fj.1)
    have b : H*hits v n ≤ H+B := by
      by_cases r : 0 < hits v n
      · obtain ⟨i,j,c,d,e,g,k⟩ := span v n r
        simp [v] at e g
        have l := width i j c d e.1 g.1 (e.2.trans g.2.symm)
        have w := Nat.mul_le_mul_left H k
        rw [Nat.mul_add,Nat.mul_one] at w
        omega
      · rw [show hits v n = 0 by omega,Nat.mul_zero];omega
    rw [split n (by omega),Nat.mul_add,Nat.succ_mul]
    exact Nat.add_le_add a b
#print axioms rows
end RatioMass

namespace RatioMass
open OddCharge LandingSpread Clock24 CrossScale

theorem mass (A N c D M L R : Nat) (f : Nat → Bool) (i j : Nat → Nat)
    (pa : 0 < A) (pn : 2 ≤ N) (pc : c < 2*A) (pd : D ≤ N)
    (pr : 8 ≤ R) (cap : R*L ≤ 3*M+4)
    (x : Nat → Nat) (form : ∀ a, x a = A*(N+a)+c)
    (good : ∀ a < N, f a = true → Prefix (x a) (i a) M L ∧ Prefix (x a+A*D) (j a) M L)
    (same : ∀ a b, a ≤ b → b < N → f a = true → f b = true →
      run (x a) (i a)*run (x b+A*D) (j b) = run (x a+A*D) (j a)*run (x b) (i b)) :
    R*D*hits f N ≤ (2*L+1)*(R*D+32*(N*N)) := by
  let t := fun a => odds (x a) (i a) + L - odds (x a+A*D) (j a)
  apply rows f t
  · intro a ha fa
    have p := (good a ha fa).1.1
    unfold t
    omega
  intro a b ab hb fa fb eq
  obtain ⟨u,v⟩ := good a (by omega) fa
  obtain ⟨w,z⟩ := good b hb fb
  have count : odds (x a) (i a) + odds (x b+A*D) (j b) =
      odds (x a+A*D) (j a) + odds (x b) (i b) := by
    have p := v.1
    have q := z.1
    unfold t at eq
    omega
  have cross := same a b ab hb fa fb
  have xb : x b = x a + A*(b-a) := by
    rw [form b,form a,show N+b=N+a+(b-a) by omega,Nat.mul_add A (N+a)]
    omega
  rw [xb] at w z count cross
  have lower : A*N ≤ x a := by
    rw [form a,Nat.mul_add]
    omega
  have low := Nat.mul_pos pa (show 0<N by omega)
  have smallD := Nat.le_trans (Nat.mul_le_mul_left A pd) lower
  have smallW := Nat.le_trans (Nat.mul_le_mul_left A (show b-a ≤ N by omega)) lower
  have h := highSpread _ _ _ _ _ _ _ _ _ _ cross count (by omega) smallD smallW u v w z pr cap
  have up : ∀ d ≤ N, x a + A*d ≤ A*(4*N) := by
    intro d hd
    have k := Nat.mul_le_mul_left A (show N+a+d+2 ≤ 4*N by omega)
    rw [Nat.mul_add A (N+a+d),Nat.mul_add A (N+a),Nat.mul_comm A 2] at k
    rw [form a]
    omega
  rw [Nat.mul_assoc R D]
  exact affineWidth _ _ _ _ _ _ pa h (up D pd) (up _ (by omega))
#print axioms mass
end RatioMass
