import FloorDensity
import FloorRoot
namespace FloorRootDensity
open FloorRoot FloorBand FloorTernary GateTest CrossScale Clock24 TriplePath
open CollatzPredecessorDensity CollatzDensity OddCharge FoldShell WordCover

theorem shortcut (a x : Nat) (p : a%2=1) : Reaches x a ↔ Hits a x := by
  change (∃ t, Erdos1135.collatzStep^[t] x = a) ↔ _
  simp only [ordinaryOrbit]
  constructor
  · rintro ⟨n,h⟩
    induction n using Nat.strongRecOn generalizing x with
    | ind n ih =>
      cases n with
      | zero => exact ⟨0,h⟩
      | succ n =>
        suffices Hits a (T x) by
          obtain ⟨i,f⟩ := this
          exact ⟨1+i,by rw [shifted];exact f⟩
        by_cases e : x%2=0
        · rw [show T x=C x by simp [T,C,e]]
          exact ih n (by omega) _ h
        · cases n with
          | zero =>
            change C x=a at h
            simp only [C,if_neg e] at h
            omega
          | succ j =>
            rw [show T x=C (C x) by simp [C,T,e,show (3*x+1)%2=0 by omega]]
            exact ih j (by omega) _ h
  · rintro ⟨n,h⟩
    induction n generalizing x with
    | zero => exact ⟨0,h⟩
    | succ j ih =>
      rw [Nat.add_comm,shifted] at h
      obtain ⟨i,g⟩ := ih (T x) h
      by_cases e : x%2=0
      · rw [show T x=C x by simp [T,C,e]] at g
        exact ⟨i+1,g⟩
      · rw [show T x=C (C x) by simp [C,T,e,show (3*x+1)%2=0 by omega]] at g
        exact ⟨i+2,g⟩

theorem counted (a N : Nat) (p : a%2=1) :
    countBelow (predecessors a) N=prefixHits a N := by
  classical
  have mem (x : Nat) : x ∈ predecessors a ↔ 0<x ∧ Hits a x := by
    change (0<x ∧ Reaches x a) ↔ _
    rw [shortcut a x p]
  unfold countBelow Erdos1135.Terras.natCount prefixHits FoldShell.sum
  cases N with
  | zero => simp [bill]
  | succ n =>
    rw [Nat.succ_sub_one]
    induction n with
    | zero => rw [Nat.count_succ];simp [mem,bill]
    | succ n ih =>
      rw [Nat.count_succ,ih,bill,Nat.add_comm 1 n]
      by_cases t : Hits a (n+1) <;> simp [mem,t,indicator,bit]

theorem shell (a : Nat) (p : a%2=1) (q : a%3≠0) :
    ∃ c L : Nat, ∀ N≥L, N≤c*sum (indicator a) N N := by
  obtain ⟨r,hr,L,t⟩ := predecessors_positive_lower_density (a:=a) (by omega)
    (fun g => q (Nat.mod_eq_zero_of_dvd g))
  obtain ⟨c,hc⟩ := exists_nat_gt (1 / r)
  have one : (1 : ℝ) ≤ (c : ℝ) * r := ((div_lt_iff₀ hr).mp hc).le
  refine ⟨2*c*(2*c),L+1,?_⟩
  intro N h
  have u := t N (by omega)
  rw [counted a N p] at u
  have v : (N : ℝ) ≤ ((c * prefixHits a N : Nat) : ℝ) := by
    calc
      (N : ℝ) = 1*N := (one_mul _).symm
      _ ≤ ((c : ℝ)*r)*N := mul_le_mul_of_nonneg_right one (Nat.cast_nonneg N)
      _ = (c : ℝ)*(r*N) := mul_assoc _ _ _
      _ ≤ (c : ℝ)*prefixHits a N := mul_le_mul_of_nonneg_left u (Nat.cast_nonneg c)
      _ = _ := (Nat.cast_mul _ _).symm
  exact FloorRoot.shellLower a p N (2*c) c (by omega) (Nat.cast_le.mp v)
    (Nat.le_of_lt Nat.lt_two_pow_self)

theorem fixed (a : Nat) (p : a%2=1) (q : a%3≠0) :
    ∃ c L : Nat, ∀ d≥L, ∀ J, 2*2^d≤3^J → 3^J≤6*2^d →
      ∀ w, Flow w J →
      3^d ≤ (51*(8*c))^3 * CentralSupport.weight d (2^d) (single a w c d J) := by
  obtain ⟨c,L,h⟩ := shell a p q
  refine ⟨c,L+9*steps c+4*a+8*c+1,?_⟩
  intro d r J l t w f
  have u : d<2^d := Nat.lt_two_pow_self
  apply FloorRoot.support a w J c d (by omega) f l t _ (h _ (by omega))
  intro s e
  have v : s<2^s := Nat.lt_two_pow_self
  unfold CentralSupport.cost CentralSupport.delta at e
  apply Nat.lt_of_not_ge
  intro z
  let m := 2*s-d+(d-2*s)
  have b := Nat.mul_le_mul (show 8*c+1≤2*m by unfold m;omega) (show d≤2*m by unfold m;omega)
  change m*m ≤ _ at e
  rw [Nat.add_mul,Nat.mul_assoc,Nat.one_mul,Nat.mul_mul_mul_comm] at b
  rw [Nat.mul_assoc] at e
  omega

#print axioms shell
#print axioms fixed
end FloorRootDensity
