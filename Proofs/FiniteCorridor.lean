import MobileFuture
import CorridorTest
import Proofs.ReverseTable
import RootCorridor

namespace FiniteCorridor
open CrossScale Clock24 FloorRoot FloorBand FloorUnion WordClasses RootCorridor
open WordCover CentralSupport FutureFloor ReverseSieve
open Classical

/-- Only bounded tests, including for a possible future collision with a
smaller unit. The ledger labels are truncated at the same horizon N. -/
def Pass (a c d J m N : Nat) (l : List FlowCover.Cell) (B z q : Nat → Nat) (v : Key) :=
  (∃ i<2^d, Test (radius d (steps c)) (9*steps c) N (2^d+i) ∧
    ¬ FlowCover.Covered J l (2^d+i) ∧ key d (2^d+i)=v) ∧
  cost d v.2 ≤ 2*c*d ∧
  (∀ j<m, ∀ t≤N, ¬MobileLedger.Pay ⟨B j,z j,t,q j⟩ d v) ∧
  ∀ t≤N, a≤run v.1 t ∧
    (run v.1 t≤2*a → run v.1 t % 384 ≠ 73) ∧
    (∀ y<a, ∀ j≤N, run y j=run v.1 t → 2*a≤3*y+1 ∧ y%3=0) ∧
    (∀ r ∈ table, run v.1 t % modulus r=r.residue →
      a ≤ r.src + stride r * (run v.1 t / modulus r))

theorem passes {a c d J m : Nat} {l : List FlowCover.Cell} {B z q : Nat → Nat}
    {v : Key} (g : Minimum a) (h : Restricted a c d J l B z q m v) (N : Nat) :
    Pass a c d J m N l B z q v := by
  obtain ⟨⟨⟨i,hi,⟨low,fall⟩,nc,e⟩,cent,hit,avoid,_,_⟩,⟨_,_,_,corr⟩,bad⟩ := h
  have p : 0<v.1 := by
    have u := corr.1 0
    rw [run] at u
    have := g.1
    omega
  have b := barrier g p (bad 0)
  refine ⟨⟨i,hi,⟨?_,fall⟩,nc,e⟩,cent,?_,?_⟩
  · intro y hy j _ r
    exact low ⟨y,hy,j,r⟩
  · intro j hj t _ r
    exact avoid j hj ⟨t,r⟩
  · intro t _
    refine ⟨corr.1 t,?_,?_,?_⟩
    · intro hi e
      apply MobileFuture.exclude73 g hit hi (run v.1 t / 384)
      have := Nat.mod_add_div (run v.1 t) 384
      omega
    · intro y hy j _ r
      have u := b t y j r
      exact ⟨u.1,Classical.byContradiction (fun f => Nat.not_le_of_gt hy (u.2 f))⟩
    · intro r mem eq
      exact futureBound b t r (of_decide_eq_true (List.all_eq_true.mp validTable r mem)) eq

noncomputable def score (a c d J m N : Nat) (l : List FlowCover.Cell) (B z q : Nat → Nat) :=
  (51*(2*(8*c)))^3 * CentralSupport.weight d (2^d)
    (fun v => bit (Pass a c d J m N l B z q v))

theorem bound {a : Nat} (g : Minimum a) (c d J m N : Nat) (l : List FlowCover.Cell)
    (B z q : Nat → Nat) :
    (51*(2*(8*c)))^3 * CentralSupport.weight d (2^d)
      (fun v => bit (Restricted a c d J l B z q m v)) ≤ score a c d J m N l B z q := by
  apply Nat.mul_le_mul_left
  unfold CentralSupport.weight
  generalize keys d (2^d) (2^d) = ks
  induction ks with
  | nil => exact Nat.le_refl _
  | cons v ks ih =>
    rw [total,total]
    apply Nat.add_le_add _ ih
    apply Nat.mul_le_mul_right
    by_cases h : Restricted a c d J l B z q m v
    · simp [bit,h,passes g h N]
    · simp [bit,h]


theorem refines {a c d J m N : Nat} {l : List FlowCover.Cell} {B z q : Nat → Nat}
    {v : Key} (ha : 1<a) (p : Pass a c d J m N l B z q v) :
    CorridorTest.Candidate a c d J N m l B z q v := by
  obtain ⟨i,h,r,f⟩ := p
  refine ⟨i,h,r,fun t e => (f t e).1,?_,?_⟩
  · intro t e y l j k g
    have u := (f t e).2.2.1 y l j k g
    exact ⟨u.2,fun _ => u.1⟩
  · intro t e b
    cases t with
    | zero => exact Or.inl rfl
    | succ t =>
      right
      have := (f t (by omega)).1
      rw [run] at b
      rw [Nat.add_sub_cancel]
      unfold T at b
      split at b <;> omega

theorem sharper {a : Nat} (ha : 1<a) (c d J m N : Nat) (l : List FlowCover.Cell)
    (B z q : Nat → Nat) :
    score a c d J m N l B z q ≤ CorridorTest.screen a c d J N m l B z q := by
  unfold score CorridorTest.screen
  apply Nat.mul_le_mul_left
  unfold CentralSupport.weight
  generalize keys d (2^d) (2^d) = ks
  induction ks with
  | nil => exact Nat.le_refl _
  | cons v ks ih =>
    rw [total,total]
    apply Nat.add_le_add _ ih
    apply Nat.mul_le_mul_right
    by_cases h : Pass a c d J m N l B z q v
    · simp [bit,h,refines ha h]
    · simp [bit,h]

end FiniteCorridor
