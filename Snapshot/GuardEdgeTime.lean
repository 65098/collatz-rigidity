-- Lean 4.19 / 4.30-rc2. GuardImpostor + RiseClock + GuardSwitch.
import RiseClock
namespace GuardEdgeTime
open GuardSwitch CrossScale Clock24 GuardImpostor

theorem edge {a q r : Nat} (e : a+1=2^(2*r+2)*q) (m : q%4=1)
    (d : 3^(2*r+3) ∣ a-1) (p : 1<a) :
    Check a (2*r+3) ∧ ¬Check a (2*r+4) := by
  have v : 3^(2*r)%4=1 := by
    rw [Nat.pow_mul]
    clear e d
    induction r with
    | zero => rfl
    | succ i ih => rw [Nat.pow_succ];omega
  have l : (3^(2*r+1)*q)%2^2=3 := by
    rw [Nat.pow_succ,Nat.mul_mod,Nat.mul_mod (3^_) 3]
    change ((3^(2*r)%4*(3%4))%4*(q%4))%4=3
    rw [v,m]
  refine ⟨?_,(RiseClock.reject (h:=2*r) (by decide : 0<1) e RiseClock.short l).2⟩
  have w : ∀ y<a, ∀ i≤2*r+3, ∀ t≤2*r+2, run y i≠run a t := by
    intro y b i u t f h
    exact check p (Nat.dvd_trans (Nat.pow_dvd_pow 2 f) ⟨q,e⟩) b
      (Nat.dvd_trans (Nat.pow_dvd_pow 3 (by omega : i-t≤2*r+3)) d) h
  have h := RiseClock.climb e
  rw [Nat.pow_succ,Nat.mul_assoc] at h
  have o : run a (2*r+2)%2=0 := by
    have z : (3^(2*r+1)*3*q)%4=1 := by
      rw [Nat.mul_right_comm];omega
    rw [← Nat.mul_assoc] at h
    omega
  have s : run a (2*r+3)%3≠2 := by
    rw [Nat.mul_left_comm] at h;rw [run,T,if_pos o];omega
  intro y b _ i u t f j
  by_cases x : t≤2*r+2
  · exact w y b i u t x j
  rw [show t=2*r+3 by omega] at j
  cases i with
  | succ i =>
    exact w y b i (by omega) _ (Nat.le_refl _) (unique_back j rfl s)
  | zero =>
    have k : 2*2^(2*r+2)≤3^(2*r+2) := by
      rw [Nat.pow_add,Nat.pow_add]
      have := Nat.pow_le_pow_left (by decide : 2≤3) (2*r)
      omega
    have := Nat.mul_le_mul_right q k
    have g := RiseClock.climb e
    rw [Nat.mul_assoc,← e,← g] at this
    rw [run,run,T,if_pos o] at j
    omega

theorem sharp (r : Nat) :
    ∃ a, 12*6^(2*r+2)≤a ∧ a<24*6^(2*r+2) ∧ a%36=19 ∧
      Check a (2*r+3) ∧ ¬Check a (2*r+4) ∧ 2*r+4≤a.log2 ∧ ¬Check a a.log2 := by
  let n := 2*r+2
  have b : 4≤2^n := Nat.pow_le_pow_right (by decide : 0<2) (by unfold n;omega : 2≤n)
  have v : 2^n%3=1 := by
    unfold n
    rw [show 2*r+2=2*(r+1) by omega,Nat.pow_mul]
    clear b
    induction r with
    | zero => rfl
    | succ r ih => rw [Nat.pow_succ];omega
  obtain ⟨m,d,l,e⟩ := ternary (2^n) (2^n*4) (n+1) (by omega) (by omega)
  let q := 1+4*(m+3^(n+1))
  let a := 2^n*q-1
  have eq : 2^n*q=2^n+2^n*4*m+2^n*4*3^(n+1) := by
    unfold q;rw [Nat.mul_add,Nat.mul_one,← Nat.mul_assoc,Nat.mul_add,← Nat.add_assoc (2^n)]
  have f : 2^n*4*3^(n+1)=12*6^n := by
    rw [Nat.pow_succ 3 n,show 6=2*3 by decide,Nat.mul_pow,show 12=4*3 by decide];ac_rfl
  have u := Nat.mul_le_mul_left (2^n*4) (show m+1≤3^(n+1) by omega)
  rw [Nat.mul_succ] at u
  have h : a+1=2^n*q := by unfold a;omega
  have low : 12*6^n≤a := by omega
  have hi : a<24*6^n := by omega
  have div : 3^(n+1) ∣ a-1 := by
    refine ⟨d+2^n*4,?_⟩
    rw [Nat.mul_add,Nat.mul_comm (3^_) (2^n*4)]
    omega
  have p := edge (r:=r) h (by unfold q;omega) div (by omega)
  have g : 2*r+4≤a.log2 := by
    apply (Nat.le_log2 (by omega : a≠0)).mpr
    change 2^(n+2)≤a
    rw [Nat.pow_add]
    have := Nat.pow_le_pow_left (by decide : 2≤6) n
    omega
  have z : a%36=19 := by
    obtain ⟨i,w⟩ := Nat.dvd_trans (Nat.pow_dvd_pow 3 (by unfold n;omega : 2≤n+1)) div
    have t : 4 ∣ a+1 := Nat.dvd_trans (Nat.pow_dvd_pow 2 (by unfold n;omega : 2≤n)) ⟨q,h⟩
    omega
  exact ⟨a,low,hi,z,p.1,p.2,g,fun c => p.2 fun y l s i j t k => c y l s i
    (Nat.le_trans j g) t (Nat.le_trans k g)⟩
#print axioms edge
#print axioms sharp
end GuardEdgeTime
