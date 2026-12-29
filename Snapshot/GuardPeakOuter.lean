-- Lean 4.19 / 4.30-rc2. The first odd input need not be a unit.
import GuardPeakLag
namespace GuardPeakOuter
open CrossScale Clock24 StableEntry GuardPeakLag

theorem oddUnit {x : Nat} (o : x%2=1) : T x%3≠0 := by
  unfold T;split <;> omega

theorem seen {y i : Nat} (p : 0<odds y i) : run y i%3≠0 := by
  induction i with
  | zero => simp [odds] at p
  | succ i ih =>
    rw [odds] at p
    by_cases h : run y i%2=1
    · exact oddUnit h
    exact GateTest.unit (run y i) 1 (ih (by omega))

theorem charge {a b y n : Nat} (g : Guard a b) (hit : run y n=b) (j : Nat) (l : j≤n) :
    (6*a)*(2^j*run y j) ≤ (6*a)*(3^odds y j*y)+
      (2*odds y j + if odds y j=0 then 0 else 1)*(2^j*run y j) := by
  have low (i : Nat) (h : i≤n) (u : run y i%3≠0) : a≤run y i :=
    g 0 _ (n-i) u (by rw [← shifted,Nat.add_sub_of_le h,hit];rfl)
  induction j with
  | zero => simp [odds,run]
  | succ j ih =>
    have z := ih (by omega)
    rw [odds,run,Nat.pow_succ 2 j,Nat.mul_assoc (2^j)]
    by_cases h : run y j%2=0
    · rw [h,Nat.add_zero,show 2*T (run y j)=run y j by unfold T;rw [if_pos h];omega]
      exact z
    have o : run y j%2=1 := by omega
    have w : 2*T (run y j)=3*run y j+1 := by unfold T;rw [if_neg h];omega
    let s := odds y j
    let m := 2*s + if s=0 then 0 else 1
    let k := if s=0 then 3 else 2
    have cost : 6*(2^j*a) ≤ k*(2^j*(3*run y j+1)) := by
      rw [← Nat.mul_assoc, Nat.mul_comm 6 (2^j),Nat.mul_assoc,Nat.mul_left_comm k]
      apply Nat.mul_le_mul_left
      unfold k s
      split
      · have t := low (j+1) l (oddUnit o)
        rw [run] at t;omega
      · have t := low j (by omega) (seen (by omega));omega
    have count : 2*(odds y j+1)+(if odds y j+1=0 then 0 else 1)=m+k := by
      unfold m k s;split <;> split <;> omega
    rw [o,count,Nat.pow_succ',Nat.mul_assoc 3,w,Nat.add_mul m k]
    rw [← Nat.add_assoc]
    apply Nat.le_trans _ (Nat.add_le_add_left cost _)
    change 6*a*(2^j*run y j) ≤ 6*a*(3^odds y j*y)+m*(2^j*run y j) at z
    rw [Nat.mul_add (2^j),Nat.mul_one,Nat.mul_left_comm (2^j) 3,
      Nat.mul_add (6*a),Nat.mul_left_comm (6*a) 3,Nat.mul_left_comm (6*a) 3,
      Nat.mul_add m,Nat.mul_left_comm m 3,Nat.mul_assoc 6 a (2^j),Nat.mul_comm a (2^j)]
    have := Nat.zero_le (m*2^j)
    omega

theorem cap {a b y n : Nat} (g : Guard a b) (hit : run y n=b) :
    (6*a)*(2^n*b) ≤ (6*a)*(3^odds y n*y)+(2*odds y n+1)*(2^n*b) := by
  have h := charge g hit n (Nat.le_refl _)
  rw [hit] at h
  exact Nat.le_trans h (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by split <;> omega)) _)

theorem barrier {a b y r j n : Nat} (big : 1<a) (p : 0<r) (q : 2≤y)
    (g : Guard a b) (e : 3^r*(y+1)=2^j*b+1) (h : run y n=b) :
    (n+1=j → a≤odds y n ∧ odds y n<r) ∧
    (n=j+1 → 3*a≤2*odds y n ∧ odds y n≤r) := by
  have c := cap g h
  have z := scaled y n
  rw [h] at z
  have t := Nat.pow_le_pow_right (by decide : 0<3) p
  have v := Nat.mul_le_mul_left (3^r) q
  rw [Nat.mul_add,Nat.mul_one] at e
  rw [Nat.mul_assoc 6,Nat.mul_assoc 6,Nat.add_mul,Nat.one_mul,Nat.mul_assoc 2] at c
  constructor
  · intro eq
    rw [← eq,Nat.pow_succ',Nat.mul_assoc] at e
    have s : odds y n<r := Nat.lt_of_not_ge fun ge => by
      have := Nat.mul_le_mul_right y (Nat.pow_le_pow_right (by decide : 0<3) ge)
      omega
    refine ⟨?_,s⟩
    have w := Nat.mul_le_mul_right y (Nat.pow_le_pow_right (by decide : 0<3) s)
    rw [Nat.pow_succ',Nat.mul_assoc] at w
    have m := Nat.mul_lt_mul_of_pos_left (show 3*(3^odds y n*y)<2*(2^n*b) by omega)
      (by omega : 0<a)
    rw [Nat.mul_left_comm a 3,Nat.mul_left_comm a 2] at m
    exact Nat.le_of_not_gt fun l => by
      have x := Nat.mul_le_mul_right (2^n*b) l
      rw [Nat.succ_mul] at x;omega
  · intro eq
    have f : 2^n*b=2*(2^j*b) := by rw [eq,Nat.pow_succ',Nat.mul_assoc]
    rw [f] at z c
    have s : odds y n≤r := Nat.le_of_not_gt fun gt => by
      have w := Nat.mul_le_mul_right y (Nat.pow_le_pow_right (by decide : 0<3) gt)
      rw [Nat.pow_succ',Nat.mul_assoc] at w
      omega
    refine ⟨?_,s⟩
    have w := Nat.mul_le_mul_right y (Nat.pow_le_pow_right (by decide : 0<3) s)
    have m := Nat.mul_lt_mul_of_pos_left (show 3^odds y n*y<2^j*b by omega) (by omega : 0<a)
    rw [Nat.mul_left_comm a 2,Nat.mul_left_comm (odds y n) 2] at c
    exact Nat.le_of_not_gt fun l => by
      have x := Nat.mul_le_mul_right (2^j*b) l
      rw [Nat.succ_mul,Nat.mul_assoc,Nat.mul_assoc 3] at x;omega

theorem displaced {a b y r i j d : Nat} (p : 0<r) (big : 1<a)
    (jp : 0<j) (g : Guard a b) (e : 3^r*(y+1)=2^j*b+1)
    (le : d≤j) (sync : run y i=run (2^j*b) d) :
    (i+1=d → a<r) ∧ (i=d+1 → 3*a≤2*r) := by
  have w : 2∣2^j*b := Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow 2 jp) _
  have q : 2≤y := by
    by_cases h : y%2=0
    · by_cases z : y=0
      · have zz (k : Nat) : run 0 k=0 := by
          induction k with
          | zero => rfl
          | succ k ih => rw [run,ih];rfl
        have c := align le sync
        rw [z,zz] at c
        have f := Nat.pow_le_pow_right (by decide : 0<3) p
        rw [← c,z,Nat.mul_zero,Nat.zero_add,Nat.mul_one] at e
        omega
      omega
    have z := Nat.dvd_mul_left_of_dvd (show 2∣y+1 by omega) (3^r)
    rw [e] at z;omega
  have h := barrier big p q g e (align le sync)
  exact ⟨fun l => by have := h.1 (by omega);omega,fun l => by have := h.2 (by omega);omega⟩
#print axioms displaced
end GuardPeakOuter
