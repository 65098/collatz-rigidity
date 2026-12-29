-- Lean 4.19 / 4.30-rc2. Quantitative refinement of SummitFlex.batch.
import SummitFlex
namespace SummitBudget
open SummitFlex SummitLift

theorem period (r : Nat) : ∃ u, 2^(2*3^r)=1+3^(r+1)*u := by
  induction r with
  | zero => exact ⟨1,rfl⟩
  | succ r ih =>
    obtain ⟨u,e⟩ := ih
    let v := 2^(2*3^r)
    have q : v%3=1 := by unfold v;rw [e,Nat.pow_succ 3 r, Nat.mul_comm _ 3, Nat.mul_assoc];omega
    have h : v*v%3=1 := by rw [Nat.mul_mod,q]
    let w := (v*v+v+1)/3
    have b : v*v+v+1=3*w := by unfold w;omega
    refine ⟨u*w,?_⟩
    rw [Nat.pow_succ 3 r,← Nat.mul_assoc,Nat.pow_mul 2,
      Nat.pow_succ 3 (r+1),Nat.mul_mul_mul_comm (3^(r+1)) 3 u w,← b]
    change v^3=1+3^(r+1)*u*(v*v+v+1)
    have z : v*(v*v+v+1)=v*v+v+1+3^(r+1)*u*(v*v+v+1) := by
      conv => lhs;lhs;rw [show v=1+3^(r+1)*u from e]
      rw [Nat.add_mul,Nat.one_mul]
    rw [Nat.mul_add,Nat.mul_add,Nat.mul_one,← Nat.mul_assoc] at z
    rw [Nat.pow_succ,Nat.pow_two];omega

theorem repeats {r t : Nat} (h : 2*3^r ∣ t) : ∃ u, 2^t=1+3^(r+1)*u := by
  obtain ⟨k,e⟩ := h
  rw [e,Nat.pow_mul]
  obtain ⟨w,b⟩ := period r
  clear e
  induction k with
  | zero => exact ⟨0,by simp⟩
  | succ k ih =>
    obtain ⟨u,g⟩ := ih
    refine ⟨u+(2^(2*3^r))^k*w,?_⟩
    rw [Nat.pow_succ]
    conv => lhs;rhs;rw [b]
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_add (3^(r+1)),← Nat.add_assoc,Nat.mul_left_comm _ (3^(r+1)),g]

-- Reduce an exponent inside A*2^t+1=C mod 3^(r+1).
theorem shorten {A C r t s : Nat} (h : Fits A C r t) (l : s≤t)
    (p : 2*3^r ∣ t-s) (g : C≤A*2^s+1) : Fits A C r s := by
  obtain ⟨u,e⟩ := repeats p
  obtain ⟨d,b⟩ := h
  have a : A*2^s+1+3^(r+1)*(A*2^s*u)=C+3^(r+1)*d := by
    conv => rhs;rw [← b,show t=s+(t-s) by omega,Nat.pow_add,e]
    rw [Nat.mul_add (2^s),Nat.mul_one,Nat.mul_add A,Nat.add_right_comm (A*2^s) 1]
    congr 2;ac_rfl
  refine ⟨d-A*2^s*u,?_⟩
  rw [Nat.mul_sub];omega

def nextR (K r : Nat) := 2*(2*3^r+K)
theorem next_ge (K r : Nat) : r≤nextR K r := by
  have := Nat.lt_two_pow_self (n:=r)
  have := Nat.pow_le_pow_left (by decide : 2≤3) r
  unfold nextR;omega

theorem boundedAdjust (K r n : Nat) (o : n%2=1) :
    ∃ t, 16384 ∣ t ∧ 3^(r+1) ∣ 2^t-1 ∧ Paid K (nextR K r) (n+t) := by
  let x := 2^n-1
  have b : 2≤2^n := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 1≤n)
  have g : x%3=1 := by unfold x;have := odd n o;omega
  have p : (2*x)%3≠0 := by omega
  have f : Fits (2*x) 0 0 0 := by
    refine ⟨(2*x+1)/3,?_⟩
    simp;omega
  obtain ⟨s,_,v⟩ := more p f r
  let i := s%(2*3^r)
  have h : i<2*3^r := Nat.mod_lt _ (Nat.mul_pos (by decide) (Nat.pow_pos (by decide)))
  obtain ⟨u,e⟩ := shorten (r:=r) (s:=i) (by simpa using v)
    (Nat.mod_le _ _) (by
      refine ⟨s/(2*3^r),?_⟩
      have h0 := Nat.mod_add_div s (2*3^r)
      unfold i;omega) (Nat.zero_le _)
  let j := i+1
  have d : 2^j*x+1=3^(r+1)*u := by
    rw [Nat.zero_add] at e
    unfold j;rw [Nat.pow_succ, Nat.mul_comm (2^i),Nat.mul_right_comm];exact e
  have y : Fits (2^(j+n)) (2^j) r 0 := by
    refine ⟨u,?_⟩
    rw [Nat.pow_zero,Nat.mul_one,Nat.pow_add,← d]
    unfold x;rw [Nat.mul_sub,Nat.mul_one]
    have := Nat.le_mul_of_pos_right (2^j) (Nat.two_pow_pos n);omega
  let R := nextR K r
  have low : r≤R := next_ge K r
  have high : 2*(j+K)≤R := by unfold R nextR j;omega
  obtain ⟨t,q,w0⟩ := more (powUnit _) y (R-r)
  rw [Nat.add_sub_of_le low] at w0
  obtain ⟨v,h0⟩ := w0
  have z : 3^(r+1) ∣ 2^t-1 := by
    apply cancel _ _ (j+n)
    obtain ⟨w,s⟩ := y
    rw [Nat.pow_zero,Nat.mul_one] at s
    have a : 3^(r+1) ∣ 3^(R+1)*v := Nat.dvd_mul_right_of_dvd
      (Nat.pow_dvd_pow 3 (by omega)) _
    have eq : 2^(j+n)*(2^t-1)+3^(r+1)*w=3^(R+1)*v := by
      change _ = _ + 3^(R+1)*v at h0
      have := Nat.le_mul_of_pos_right (2^(j+n)) (Nat.two_pow_pos t)
      rw [Nat.mul_sub,Nat.mul_one];omega
    rw [← eq] at a
    exact (Nat.dvd_add_iff_left (Nat.dvd_mul_right _ _)).mpr a
  refine ⟨t,q,z,j,high,?_⟩
  apply Nat.dvd_trans (Nat.pow_dvd_pow 3 (by omega : 2*(j+K)+1≤R+1))
  refine ⟨v,?_⟩
  rw [← Nat.pow_add,Nat.add_assoc,Nat.pow_add 2 j] at h0
  rw [Nat.mul_sub,Nat.mul_one]
  change _=_+3^(R+1)*v at h0
  have := Nat.le_mul_of_pos_right (2^j) (Nat.two_pow_pos (n+t));omega


def depth (K : Nat) : Nat → Nat
  | 0 => 0
  | N+1 => nextR K (depth K N)

theorem reducePaid {K r n s t : Nat} (h : Paid K r (n+t)) (l : s≤t)
    (p : 2*3^r ∣ t-s) : Paid K r (n+s) := by
  obtain ⟨j,b,q⟩ := h
  have c : Fits (2^(j+n)) (2^j) (2*(j+K)) t := by
    obtain ⟨d,w⟩ := q
    rw [Nat.mul_sub,Nat.mul_one] at w
    have := Nat.le_mul_of_pos_right (2^j) (Nat.two_pow_pos (n+t))
    refine ⟨d,?_⟩
    rw [← Nat.pow_add,Nat.add_assoc,Nat.pow_add 2 j];omega
  have div := Nat.dvd_trans (Nat.mul_dvd_mul (Nat.dvd_refl 2) (Nat.pow_dvd_pow 3 b)) p
  obtain ⟨d,v⟩ := shorten c l div (by
    rw [← Nat.pow_add,Nat.add_assoc,Nat.pow_add 2 j]
    have := Nat.le_mul_of_pos_right (2^j) (Nat.two_pow_pos (n+s));omega)
  rw [← Nat.pow_add,Nat.add_assoc,Nat.pow_add 2 j] at v
  refine ⟨j,b,d,?_⟩
  rw [Nat.mul_sub,Nat.mul_one]
  have := Nat.le_mul_of_pos_right (2^j) (Nat.two_pow_pos (n+s));omega

theorem batch (K N : Nat) (b : Nat → Nat) (oddB : ∀ i, b i%2=1) :
    ∃ k<3^(depth K N), ∀ i<N, Paid K (depth K N) (b i+16384*k) := by
  induction N with
  | zero => exact ⟨0,Nat.pow_pos (by decide),fun _ l => by omega⟩
  | succ N ih =>
    obtain ⟨s,_,h⟩ := ih
    have p := oddB N
    obtain ⟨t,⟨u,e⟩,z,g⟩ := boundedAdjust K (depth K N) (b N+16384*s) (by omega)
    let r := depth K (N+1)
    let k := (s+u)%3^r
    have l : k≤s+u := Nat.mod_le _ _
    refine ⟨k,Nat.mod_lt _ (Nat.pow_pos (by decide)),?_⟩
    intro i y
    have f : Paid K r (b i+16384*(s+u)) := by
      rw [Nat.mul_add,← Nat.add_assoc,← e]
      by_cases w : i=N
      · subst i;exact g
      exact keep (h _ (by omega)) (next_ge _ _) z
    refine reducePaid f (by omega) ?_
    have d : s+u-k=3^r*((s+u)/3^r) := by
      have := Nat.mod_add_div (s+u) (3^r)
      unfold k;omega
    rw [← Nat.mul_sub,d]
    refine ⟨8192*((s+u)/3^r),?_⟩
    change 16384*(3^r*((s+u)/3^r))=2*3^r*(8192*((s+u)/3^r))
    rw [show (16384:Nat)=2*8192 by decide];ac_rfl
#print axioms boundedAdjust
#print axioms batch
end SummitBudget
