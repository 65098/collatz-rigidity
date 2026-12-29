-- Lean 4.19 / 4.30.0-rc2. Source clock before a verified terminal window.
import CascadeMin
namespace CascadeShort
open CascadeMin GuardGainTail RiseExact GuardSwitch GateTest CrossScale Clock24

-- Any certified floor on the last L steps forces a lower cost on the prefix.
theorem split {x z i L u : Nat} (p : x%3≠0) (e : run x i=z)
    (f : ∀ y j, y%3≠0 → j≤L → run y j=z → u≤y) :
    2^(i-L)*(u+1)≤3^(i-L)*(x+1) := by
  have v := f (run x (i-L)) (i-(i-L)) (unit x _ p) (by omega)
    (by rw [←shifted,Nat.add_sub_of_le (by omega),e])
  exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ v)) (ceiling x (i-L))

-- Select the smallest available witness between the start and the last edge.
theorem compare {k q n : Nat} (e : 3^k*q=3^33+2^153*n) (j : Nat) (l : j≤k) :
    (j=0 ∨ j=6) →
    ((U n+1<2^(k+j)*q) ↔ k≤40+(j/6)*10) := by
  intro hj
  have aux (m : Nat) (w : m≤k) (p : 2^(m+j)*(3^33+2^153*n)≤3^m*(U n+1)) :
      2^(k+j)*q≤U n+1 := by
    rw [←e,show k=m+(k-m) by omega,Nat.pow_add 3 m] at p
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by decide : 0<3) (n:=m))
    apply Nat.le_trans _ p
    rw [show k+j=m+j+(k-m) by omega,Nat.pow_add 2 (m+j),Nat.mul_assoc,
        Nat.mul_left_comm (3^m) (2^(m+j)),Nat.mul_assoc,← Nat.mul_assoc (3^m)]
    apply Nat.mul_le_mul_left
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _))
  have pre (m : Nat) (w : k≤m) (p : 3^m*(U n+1)<2^(m+j)*(3^33+2^153*n)) :
      U n+1<2^(k+j)*q := by
    rw [← e,show m=k+(m-k) by omega,Nat.pow_add 3 k, Nat.mul_assoc] at p
    rw [show k+(m-k)+j=k+j+(m-k) by omega,Nat.pow_add 2 (k+j)] at p
    have r := Nat.lt_of_lt_of_le p (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left (2^(k+j))
      (Nat.pow_le_pow_left (by decide : 2≤3) (m-k))))
    rw [show 2^(k+j)*3^(m-k)*(3^k*q)=3^k*(3^(m-k)*(2^(k+j)*q)) by ac_rfl] at r
    exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_mul_lt_mul_left r)
  rcases hj with rfl|rfl
  · constructor
    · intro h
      by_cases t : k≤40
      · omega
      · have := aux 41 (by omega) (by unfold U;omega)
        omega
    · intro h;exact pre 40 (by omega) (by unfold U;omega)
  · constructor
    · intro h
      by_cases t : k≤50
      · omega
      · have := aux 51 (by omega) (by unfold U;omega)
        omega
    · intro h;exact pre 50 (by omega) (by unfold U;omega)

theorem source {a k q n : Nat} (u : a%3≠0)
    (h : a+1=2^(k+6)*q) (e : 3^k*q=3^33+2^153*n) :
    ∃ y, 64*(y+1)=a+1 ∧ y<a ∧ y%3≠0 ∧ run y (k+153)=Z n ∧
      (U n<y ↔ k≤40) ∧ (U n<a ↔ k≤50) := by
  have b : (2^k*q-1)%3≠0 := by
    rw [Nat.pow_add,Nat.mul_comm (2^k),Nat.mul_assoc] at h
    omega
  have m := cascade (V:=3^k*q) (by rw [e,Nat.add_mul_mod_self_left])
  obtain ⟨y,w,l,t,f⟩ := unitLink h (by decide : 0<6) b m
  have d := compare e 0 (by omega) (by omega)
  rw [Nat.add_zero] at d
  have v : U n+1<2^(k+6)*q ↔ k≤50 := by
    by_cases z : 6≤k
    · exact compare e 6 z (.inr rfl)
    have b : U n+1<2^k*q := d.mpr (by omega)
    exact iff_of_true (Nat.lt_of_lt_of_le b (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right
      (by decide : 0<2) (by omega)))) (by omega)
  rw [last h e] at f
  rw [Nat.pow_add,Nat.mul_comm (2^k),Nat.mul_assoc] at h v
  have eq : y+1=2^k*q := Nat.eq_of_mul_eq_mul_left (by decide : 0<64) (w.trans h)
  have du : U n+1<y+1 ↔ k≤40 := by rw [eq];exact d
  have da : U n+1<a+1 ↔ k≤50 := by rw [h];exact v
  exact ⟨y,w,l,t,f,by omega,by omega⟩

theorem minClock {a k q n x i : Nat} (h : a+1=2^(k+6)*q)
    (e : 3^k*q=3^33+2^153*n) (p : x%3≠0) (u : x<a) (j : run x i=Z n)
    (large : 51≤k) : 52≤i ∧ k+2≤i := by
  have b := split (L:=52) (u:=U n) p j (fun _ _ o s w => least o s w)
  by_cases z : k≤(i-52)+50
  · omega
  let r := i-52
  have r0 : 2^(51+6)*(3^33+2^153*n)≤3^51*(U n+1) := by unfold U;omega
  rw [← e] at r0
  have c : 3^r*(2^(k+6)*q)≤2^r*(U n+1) := by
    apply Nat.le_of_mul_le_mul_left _ (show 0<3^51 from Nat.pow_pos (by decide))
    calc
      _ = (2^r*2^57)*(3^r*3^51)*2^(k-(r+51))*q := by
        have t : 2^(k+6)=2^r*2^57*2^(k-(r+51)) := by
          rw [← Nat.pow_add,← Nat.pow_add];congr 1;unfold r;omega
        rw [t];ac_rfl
      _ ≤ (2^r*2^57)*(3^r*3^51)*3^(k-(r+51))*q :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _))
      _ = 2^r*(2^57*(3^k*q)) := by
        rw [show (3:Nat)^k=3^r*3^51*3^(k-(r+51)) by
          rw [← Nat.pow_add,← Nat.pow_add];congr 1;unfold r;omega];ac_rfl
      _ ≤ 2^r*(3^51*(U n+1)) := Nat.mul_le_mul_left _ r0
      _ = _ := by ac_rfl
  rw [← h] at c
  have := Nat.le_of_mul_le_mul_left (Nat.le_trans c b) (Nat.pow_pos (by decide))
  omega
#print axioms source
#print axioms minClock
end CascadeShort
