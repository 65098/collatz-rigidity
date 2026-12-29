import LowTransfer
namespace PhaseFork
open OddCharge ChargeSeparation ChargeLanding Clock24 CrossScale LandingSpread

-- W = top / 3^s at the cut.
def den (x i : Nat) := 3^(odds x i)

theorem grow (a b n K : Nat) (h : b ≤ a) (g : b ≤ K*(a-b)) :
    (K+n)*b^n ≤ K*a^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e := Nat.mul_le_mul_right (b^n) (Nat.le_trans g
      (Nat.mul_le_mul_right (a-b) (Nat.le_add_right K n)))
    have f := Nat.mul_le_mul_right a ih
    rw [Nat.mul_assoc K] at f
    rw [Nat.pow_succ,Nat.pow_succ,← Nat.add_assoc,Nat.add_mul,Nat.one_mul]
    apply Nat.le_trans _ f
    have s : (K+n)*b^n*a = (K+n)*(b^n*b)+(K+n)*(a-b)*b^n := by
      conv => lhs; rhs; rw [show a=b+(a-b) by omega]
      rw [Nat.mul_add,Nat.mul_assoc]
      congr 1
      ac_rfl
    rw [s]
    apply Nat.add_le_add_left
    rwa [Nat.mul_comm]

theorem slow (a b n K : Nat) (h : b ≤ a) (g : K*(a-b) ≤ b) :
    K*a^n ≤ K*b^n+n*a^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have f := Nat.mul_le_mul_right b ih
    have u := Nat.mul_le_mul_left (a^n) (Nat.le_trans g h)
    have w := Nat.mul_le_mul_left (n*a^n) h
    have eq : K*a^n*a = K*a^n*b+a^n*(K*(a-b)) := by
      conv => lhs; rhs; rw [show a=b+(a-b) by omega]
      rw [Nat.mul_add];congr 1;ac_rfl
    rw [Nat.pow_succ,Nat.pow_succ,Nat.succ_mul,← Nat.mul_assoc,← Nat.mul_assoc K (b^n),
      ← Nat.mul_assoc n,eq]
    rw [Nat.add_mul] at f
    omega

theorem powers (a b r : Nat) (p : 0<r) (h : b ≤ a)
    (lo : b ≤ 32*r*(a-b)) (hi : 3*r*(a-b) ≤ b) :
    33*b^r ≤ 32*a^r ∧ 2*a^r ≤ 3*b^r := by
  have u := grow a b r (32*r) h lo
  have v := slow a b r (3*r) h hi
  rw [show 32*r+r=33*r by omega, Nat.mul_assoc,Nat.mul_assoc] at u
  rw [Nat.mul_assoc,Nat.mul_assoc] at v
  constructor
  · apply Nat.le_of_mul_le_mul_left _ p
    rw [Nat.mul_left_comm r 33,Nat.mul_left_comm r 32];exact u
  · apply Nat.le_of_mul_le_mul_left _ p
    rw [Nat.mul_left_comm r 2,Nat.mul_left_comm r 3];omega

theorem adjusted (x y a b r : Nat) (p : 0<r) (le : x≤y)
    (lo : x ≤ 16*r*(y-x)) (hi : 4*r*(y-x) ≤ x)
    (g : x≤b) (h : y≤a)
    (e : 128*r*(b-x) ≤ x) (f : 128*r*(a-y) ≤ y) :
    33*b^r ≤ 32*a^r ∧ 2*a^r ≤ 3*b^r := by
  rw [Nat.mul_assoc,Nat.mul_sub] at lo hi e f
  have q (i j : Nat) (k : i ≤ j) : j+r*i ≤ i+r*j := by
    have z := Nat.mul_le_mul_left (r-1) k
    rw [Nat.sub_mul,Nat.sub_mul,Nat.one_mul,Nat.one_mul] at z
    have t := Nat.mul_le_mul_right i p
    have u := Nat.mul_le_mul_right j p
    rw [Nat.one_mul] at t u
    omega
  have m := q x y le
  have n := q x b g
  have o := q y a h
  apply powers a b r p
  · apply Nat.le_of_mul_le_mul_left _ p;omega
  · rw [Nat.mul_assoc,Nat.mul_sub];omega
  · rw [Nat.mul_assoc,Nat.mul_sub];omega

theorem scale (x i r t : Nat) (g : (128*r+1)*loss x i ≤ top x i) :
    x*(den x i*t) ≤ top x i*t ∧
    128*r*(top x i*t-x*(den x i*t)) ≤ x*(den x i*t) := by
  have p := ordered x i
  unfold loss at g
  rw [Nat.succ_mul,Nat.mul_sub] at g
  have e : 128*r*(top x i-base x i) ≤ base x i := by
    rw [Nat.mul_sub];omega
  have w := Nat.mul_le_mul_right t e
  rw [Nat.mul_assoc (128*r),Nat.sub_mul] at w
  rw [← Nat.mul_assoc x,Nat.mul_comm x]
  exact ⟨Nat.mul_le_mul_right _ p,w⟩

def Window (r u v x i : Nat) : Prop :=
  ∃ k l : Nat, 100*(2^k*top x i^r*v) ≤ 101*(2^l*den x i^r*u) ∧
    100*(2^l*den x i^r*u) ≤ 101*(2^k*top x i^r*v)

theorem disjoint (a b k l : Nat) (p : 0<b) (lo : 33*b ≤ 32*a) (hi : 2*a ≤ 3*b)
    (s : 10000*(2^k*a) ≤ 10201*(2^l*b))
    (t : 10000*(2^l*b) ≤ 10201*(2^k*a)) : False := by
  by_cases h : l≤k
  · have w := Nat.mul_le_mul_right a (Nat.pow_le_pow_right (by decide : 0<2) h)
    have z := Nat.le_trans (Nat.mul_le_mul_left 10000 w) s
    rw [Nat.mul_left_comm 10000,Nat.mul_left_comm 10201] at z
    have := Nat.le_of_mul_le_mul_left z (Nat.pow_pos (by decide))
    omega
  · have w := Nat.mul_le_mul_right b (Nat.pow_le_pow_right (by decide : 0<2)
      (show k+1≤l by omega))
    have z := Nat.le_trans (Nat.mul_le_mul_left 10000 w) t
    rw [Nat.pow_succ,Nat.mul_assoc,Nat.mul_left_comm 10000,Nat.mul_left_comm 10201] at z
    have := Nat.le_of_mul_le_mul_left z (Nat.pow_pos (by decide))
    omega

theorem combine (a b c d k l m n u v : Nat) (pu : 0<u) (pv : 0<v)
    (p : 100*(2^k*a*v) ≤ 101*(2^l*b*u))
    (q : 100*(2^n*d*u) ≤ 101*(2^m*c*v)) :
    10000*(2^(k+n)*(a*d)) ≤ 10201*(2^(l+m)*(b*c)) := by
  have z := Nat.mul_le_mul p q
  rw [Nat.mul_mul_mul_comm 100,Nat.mul_mul_mul_comm 101,
    Nat.mul_mul_mul_comm (2^k*a),Nat.mul_mul_mul_comm (2^l*b),Nat.mul_comm u v,
    ← Nat.mul_assoc  (100*100),← Nat.mul_assoc (101*101)] at z
  rw [Nat.pow_add,Nat.pow_add,Nat.mul_mul_mul_comm (2^k),Nat.mul_mul_mul_comm (2^l)]
  exact Nat.le_of_mul_le_mul_right z (Nat.mul_pos pv pu)

theorem fork (x y i j r u v M H : Nat)
    (px : 0<x) (pu : 0<u) (pv : 0<v) (p : 0<r) (le : x≤y)
    (lo : x ≤ 16*r*(y-x)) (hi : 4*r*(y-x) ≤ x)
    (cx : Prefix x i M H) (cy : Prefix y j M H) (cap : (128*r+1)*H ≤ 3*M+4)
    (wx : Window r u v x i) (wy : Window r u v y j) : False := by
  let t := den x i*den y j
  have g := scale x i r (den y j) (small _ _ _ _ _ cx cap)
  have h := scale y j r (den x i) (small _ _ _ _ _ cy cap)
  rw [Nat.mul_comm (den y j) (den x i)] at h
  have a := Nat.mul_le_mul_right t lo
  have b := Nat.mul_le_mul_right t hi
  rw [Nat.mul_assoc (16*r),Nat.sub_mul] at a
  rw [Nat.mul_assoc (4*r),Nat.sub_mul] at b
  obtain ⟨s,w⟩ := adjusted _ _ _ _ r p (Nat.mul_le_mul_right t le) a b g.1 h.1 g.2 h.2
  rw [Nat.mul_pow,Nat.mul_pow] at s w
  obtain ⟨k,l,e,f⟩ := wx
  obtain ⟨m,n,o,z⟩ := wy
  have c := combine _ _ _ _ _ _ _ _ _ _ pu pv o f
  have d := combine _ _ _ _ _ _ _ _ _ _ pu pv e z
  rw [Nat.mul_comm (den y j^r),Nat.add_comm n k] at c
  rw [Nat.mul_comm (den x i^r),Nat.add_comm l m] at d
  exact disjoint _ _ _ _ (Nat.mul_pos (Nat.pow_pos (pos x i px))
    (Nat.pow_pos (Nat.pow_pos (by decide)))) s w c d

--  W * (3^s * rho_suffix) = 2^(i+k) * endpoint.
def jointNum (x i k : Nat) := 3^(odds x (i+k))*top (run x i) k
def jointDen (x i k : Nat) := base (run x i) k

theorem joint (x i k : Nat) :
    top x i * jointNum x i k =
    den x i * jointDen x i k * (2^(i+k)*run x (i+k)) := by
  unfold jointNum jointDen den base top
  rw [splitOdds,shifted,Nat.pow_add,Nat.pow_add];ac_rfl

theorem meet (x y i j k l : Nat) (e : run x (i+k)=run y (j+l)) :
    (top x i * den y j) * (jointNum x i k * jointDen y j l) * 2^(j+l) =
    (top y j * den x i) * (jointNum y j l * jointDen x i k) * 2^(i+k) := by
  rw [Nat.mul_mul_mul_comm (top x i),Nat.mul_mul_mul_comm (top y j),joint,joint,e]
  ac_rfl
#print axioms fork
#print axioms meet
end PhaseFork
