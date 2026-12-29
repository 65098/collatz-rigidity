import SixReturn
namespace HeightGain
open CrossScale Clock24 JointReturn SixReturn

def N (v : Nat) := 16384*v+30
def Peak (v : Nat) := 41472*v+80
def End (v : Nat) := 729*v+2

def Safe (H x : Nat) := ∃ j, run x j=1 ∧ ∀ i≤j, run x i≤H

theorem back (H x : Nat) (p : x≤H) (e : Safe H (T x)) : Safe H x := by
  obtain ⟨j,f,h⟩ := e
  refine ⟨1+j,by rw [shifted];exact f,?_⟩
  intro i hi
  cases i with
  | zero => exact p
  | succ i => rw [Nat.add_comm i 1,shifted];exact h _ (by omega)

theorem front (H x : Nat) (p : 2≤H) (e : Safe H x) : Safe H (T x) := by
  obtain ⟨j,f,h⟩ := e
  cases j with
  | zero =>
    rw [run] at f
    subst x
    refine ⟨1,by decide,?_⟩
    intro i hi
    rcases (show i=0 ∨ i=1 by omega) with z|z
    · rw [z];exact p
    · rw [z];exact Nat.le_trans (by decide : run (T 1) 1 ≤ 2) p
  | succ j =>
    rw [Nat.add_comm j 1,shifted] at f
    refine ⟨j,f,?_⟩
    intro i hi
    have l := h (1+i) (by omega)
    rw [shifted] at l
    exact l

theorem safePrefix (H x j : Nat) (p : 2≤H) (a : ∀ i≤j, run x i≤H) :
    Safe H x ↔ Safe H (run x j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [ih (fun i h => a i (by omega)),run]
    exact ⟨front _ _ p,back _ _ (a j (by omega))⟩

theorem left (v : Nat) :
    run (N v) 5=Peak v ∧ run (N v) 14=End v ∧ ∀ i≤14, run (N v) i ≤ Peak v := by
  refine ⟨(spec 5 16384 30 41472 80 4 v (by decide) (by decide)).1,
    (spec 14 16384 30 729 2 6 v (by decide) (by decide)).1,?_⟩
  intro i hi
  have h : (List.range 15).all (fun j => decide ((state j 16384 30).1 ≤41472 ∧
      (state j 16384 30).2.1≤80))=true := by decide +kernel
  have e : (state i 16384 30).1≤41472 ∧ (state i 16384 30).2.1≤80 :=
    of_decide_eq_true (List.all_eq_true.mp h i (List.mem_range.mpr (by omega)))
  unfold N Peak
  rw [(affine i 16384 30 v (Nat.pow_dvd_pow 2 (show i≤14 by omega))).1]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ e.1) e.2

theorem right (v : Nat) :
    run (N v+6) 14=End v ∧ ∀ i≤14, run (N v+6) i ≤ 2*N v := by
  rw [show N v+6=16384*v+36 by unfold N;omega]
  refine ⟨(spec 14 16384 36 729 2 6 v (by decide) (by decide)).1,?_⟩
  intro i hi
  have h : (List.range 15).all (fun j => decide ((state j 16384 36).1 ≤32768 ∧
      (state j 16384 36).2.1≤60))=true := by decide +kernel
  have e : (state i 16384 36).1≤32768 ∧ (state i 16384 36).2.1≤60 :=
    of_decide_eq_true (List.all_eq_true.mp h i (List.mem_range.mpr (by omega)))
  rw [(affine i 16384 36 v (Nat.pow_dvd_pow 2 (show i≤14 by omega))).1]
  have := Nat.mul_le_mul_right v e.1
  unfold N;omega

theorem blocked (v H : Nat) (p : 2≤H) (g : H<Peak v) : ¬Safe H (N v) := by
  intro a
  have f (i : Nat) : Safe H (run (N v) i) := by
    induction i with
    | zero => exact a
    | succ i ih => rw [run];exact front _ _ p ih
  obtain ⟨j,_,z⟩ := f 5
  have t := z 0 (by omega)
  rw [run,(left v).1] at t
  omega

theorem power (H k : Nat) (g : 2^k≤H) : Safe H (2^k) := by
  induction k with
  | zero => exact ⟨0,rfl,fun i hi => by rw [show i=0 by omega,run];exact g⟩
  | succ k ih =>
    apply back _ _ g
    rw [Nat.pow_succ] at *
    rw [show T (2^k*2)=2^k by unfold T;split <;> omega]
    exact ih (by omega)

theorem gain (v k : Nat) (p : End v=2^k) :
    ¬Safe (2*N v) (N v) ∧ Safe (2*N v) (N v+6) ∧ Safe (Peak v) (N v) := by
  have e := left v
  have f := right v
  refine ⟨blocked v _ (by unfold N;omega) (by unfold Peak N;omega),?_,?_⟩
  · apply (safePrefix _ _ 14 (by unfold N;omega) f.2).mpr
    rw [f.1,p]
    apply power
    rw [← p];unfold End N;omega
  · apply (safePrefix _ _ 14 (by unfold Peak;omega) e.2.2).mpr
    rw [e.2.1,p]
    apply power
    rw [← p];unfold End Peak;omega

set_option exponentiation.threshold 512 in
theorem family (j : Nat) : ∃ v, End v=2^(486*j+1) := by
  induction j with
  | zero => exact ⟨0,by decide⟩
  | succ j ih =>
    obtain ⟨v,h⟩ := ih
    have g : 2^486%729=1 := by decide +kernel
    have e := Nat.mod_add_div (2^486) 729
    rw [g] at e
    let t := 2^486/729
    refine ⟨v*2^486+2*t,?_⟩
    rw [show 486*(j+1)+1=486*j+1+486 by omega,Nat.pow_add,← h]
    unfold End t
    rw [Nat.mul_add 729,Nat.add_mul,← Nat.mul_assoc 729 v]
#print axioms gain
#print axioms family
end HeightGain

namespace HeightGain
open CrossScale Clock24 JointReturn SixReturn OddCharge TripleAverage
theorem monoHeight {H J x : Nat} (e : H≤J) (p : Safe H x) : Safe J x := by
  obtain ⟨j,g,t⟩ := p
  exact ⟨j,g,fun i hi => Nat.le_trans (t i hi) e⟩

theorem window (m v : Nat) (a : m≤v) (b : v<2*m) :
    16384*m≤N v ∧ N v+6<32768*m ∧ ¬Safe (32768*m) (N v) ∧
    (Safe (32768*m) (N v+6) ↔ Safe (32768*m) (End v)) ∧
    (Safe (32768*m) (End v) → Safe (82944*m) (N v)) := by
  have hi : N v+6<32768*m := by unfold N;omega
  have g (i : Nat) (h : i≤14) : run (N v+6) i ≤ 32768*m := by
    have w : (List.range 15).all (fun j => decide ((state j 16384 36).1 ≤16384 ∧
        (state j 16384 36).2.1≤36))=true := by decide +kernel
    have e : (state i 16384 36).1≤16384 ∧ (state i 16384 36).2.1≤36 :=
      of_decide_eq_true (List.all_eq_true.mp w i (List.mem_range.mpr (by omega)))
    rw [show N v+6=16384*v+36 by unfold N;omega,
      (affine i 16384 36 v (Nat.pow_dvd_pow 2 (show i≤14 by omega))).1]
    have := Nat.mul_le_mul_right v e.1
    omega
  refine ⟨by unfold N;omega,hi,blocked _ _ (by omega) (by unfold Peak;omega),?_,?_⟩
  · rw [safePrefix _ _ 14 (by omega) g,(right v).1]
  intro p
  have u : Peak v≤82944*m := by unfold Peak;omega
  apply (safePrefix _ _ 14 (by omega) (fun i j => Nat.le_trans ((left v).2.2 i j) u)).mpr
  rw [(left v).2.1]
  exact monoHeight (by omega) p

theorem count (m : Nat) (gain unknown : Nat → Nat)
    (p : ∀ i<m, ¬ Safe (32768*m) (N (m+i)) → Safe (82944*m) (N (m+i)) → 1≤gain i)
    (q : ∀ i<m, ¬ Safe (32768*m) (End (m+i)) → 1≤unknown i) :
    m ≤ bill gain m + bill unknown m := by
  rw [← TripleAverage.add]
  have g : ∀ i<m, 1≤gain i+unknown i := by
    intro i hi
    have u := window m (m+i) (by omega) (by omega)
    by_cases s : Safe (32768*m) (End (m+i))
    · have := p i hi u.2.2.1 (u.2.2.2.2 s)
      omega
    have := q i hi s
    omega
  have e : ∀ n≤m, n ≤ bill (fun i => gain i+unknown i) n := by
    intro n
    induction n with
    | zero => intro;omega
    | succ n ih =>
      intro t
      have := g n t
      have := ih (by omega)
      rw [bill];omega
  exact e m (by omega)
#print axioms count
end HeightGain
