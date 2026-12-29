import FoldShell
import RealWindow
namespace WordCover
open CrossScale Clock24 HeightGain ChargeLanding FoldShell
open Classical

def EqWord (d x y : Nat) := run x d = run y d ∧ odds x d = odds y d
def Low (H d y : Nat) := ∀ i≤d, run y i ≤ H
def Access (S : Nat → Prop) (H d x : Nat) :=
  ∃ y, S y ∧ EqWord d x y ∧ Low H d y
def Covered (S : Nat → Prop) (H d x : Nat) :=
  ∃ y, S y ∧ EqWord d x y ∧ Safe H y

theorem extend {i d x y : Nat} (h : EqWord i x y) (p : i≤d) : EqWord d x y := by
  rw [← Nat.add_sub_of_le p]
  exact ⟨nested h.1 _,by rw [splitOdds,splitOdds,h.1,h.2]⟩

theorem chain {i j d x y z : Nat} (h : EqWord i x y) (g : EqWord j y z)
    (p : i≤d) (q : j≤d) : EqWord d x z :=
  ⟨(extend h p).1.trans (extend g q).1,(extend h p).2.trans (extend g q).2⟩

theorem reach (x d : Nat) : (∃ i, run x i=1) ↔ ∃ i, run (run x d) i=1 := by
  constructor
  · rintro ⟨i,h⟩
    have a : ∀ n, ∃ k, run (run x n) k=1 := by
      intro n
      induction n with
      | zero => exact ⟨i,h⟩
      | succ n ih =>
        obtain ⟨k,e⟩ := ih
        cases k with
        | zero =>
          rw [run] at e
          rw [run,e]
          exact ⟨1,by decide⟩
        | succ k =>
          rw [Nat.add_comm k 1,shifted] at e
          exact ⟨k,e⟩
    exact a d
  · rintro ⟨i,h⟩
    exact ⟨d+i,by rw [shifted];exact h⟩

theorem closed {d x y : Nat} (h : EqWord d x y) : live x = live y := by
  unfold live
  simp only [reach x d,reach y d,h.1]

theorem frontAll {H y : Nat} (p : 2≤H) (s : Safe H y) (d : Nat) : Safe H (run y d) := by
  induction d with
  | zero => exact s
  | succ d ih => exact front _ _ p ih

theorem split (S : Nat → Prop) (H d x : Nat) (p : 2≤H) :
    Covered S H d x ↔ Access S H d x ∧ Safe H (run x d) := by
  constructor
  · rintro ⟨y,b,e,s⟩
    refine ⟨⟨y,b,e,?_⟩,e.1.symm ▸ frontAll p s d⟩
    intro i _
    exact ((ExitSieve.step _ _ p).mp (frontAll p s i)).1
  · rintro ⟨⟨y,b,e,l⟩,s⟩
    exact ⟨y,b,e,(safePrefix H y d p l).mpr (e.1 ▸ s)⟩

theorem mono {S : Nat → Prop} {H i d x : Nat} (h : Covered S H i x) (p : i≤d) :
    Covered S H d x := by
  obtain ⟨y,b,e,s⟩ := h
  exact ⟨y,b,extend e p,s⟩

theorem lowSlope (N i y : Nat) (a : y≤2*N) (b : 2^i≤N)
    (c : 3 * 3^(odds y i) ≤ 2 * 2^i) : run y i ≤ 2*N := by
  obtain ⟨r,h,g⟩ := RealWindow.offset y i
  have t := Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide : 0<2))) g
  have f : 2^i * run y i ≤ 3^(odds y i) * (3*N) := by
    rw [h]
    have u := Nat.mul_le_mul_left (3^(odds y i)) (show y+2^i ≤ 3*N by omega)
    rw [Nat.mul_add] at u
    omega
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by decide : 0<2) : 0<2^i)
  apply Nat.le_trans f
  rw [← Nat.mul_assoc,Nat.mul_comm _ 3,← Nat.mul_assoc,Nat.mul_comm (2^i) 2]
  exact Nat.mul_le_mul_right _ c

noncomputable def bit (p : Prop) : Nat := if p then 1 else 0

theorem partition (S : Nat → Prop) (H d x : Nat) (p : 2≤H) :
    bit (¬Covered S H d x) =
    miss H (run x d) + bit (¬ Access S H d x ∧ Safe H (run x d)) := by
  unfold bit miss
  rw [split S H d x p]
  by_cases a : Access S H d x <;> by_cases b : Safe H (run x d) <;> simp [a,b]

theorem bound (S : Nat → Prop) (H d x : Nat) (p : 2≤H) (q : S x) :
    live x ≤ miss H (run x d) ∧ miss H (run x d) ≤ bit (¬ Covered S H d x) ∧
    bit (¬ Covered S H d x) ≤ miss H x := by
  have a := dom H (run x d)
  have e : live x = live (run x d) := by unfold live;rw [reach x d]
  have b := partition S H d x p
  refine ⟨by omega,by omega,?_⟩
  by_cases t : Safe H x
  · have h : Covered S H d x := ⟨x,q,⟨rfl,rfl⟩,t⟩
    simp [bit,h]
  · simp [miss,t,bit];split <;> omega

#print axioms chain
#print axioms closed
#print axioms split
#print axioms lowSlope
#print axioms bound
end WordCover
