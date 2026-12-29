import CapResidual
import CapMean
import UnitWordBounds

/-! Cost of retaining the good prefix table with a fixed additional digit cap. -/
namespace CapGood
open Finset UnitWord UnitBudget UnitBudgetPrice UnitTail UnitBudgetWords
open StreamEdge (rho)
noncomputable section

def A (V i : ℕ) := good 500 i ∩ cube i V
def G (V i : ℕ) := op (A V i) (rho (k i))
def D (V i : ℕ) := (good 500 (i+1)).filter fun w => w.take i ∈ A V i

theorem initial {V i : ℕ} (h : 3*i+500 ≤ V) : G V i = UnitWord.G 500 i := by
  have sub : good 500 i ⊆ cube i V := by
    intro w hw
    obtain ⟨l,b⟩ := mem_cube.mp (mem_filter.mp hw).1
    exact mem_cube.mpr ⟨l,fun z hz => ⟨(b z hz).1,(b z hz).2.trans h⟩⟩
  rw [G,A,inter_eq_left.mpr sub]
  rfl

theorem form (V i : ℕ) :
    ∀ w ∈ A V i, w.length=i ∧ 10*w.sum ≤ 21*i+10*500 ∧ slow 500 w :=
  fun w hw => shape 500 i w (mem_inter.mp hw).1

theorem changeDepth (V i q : ℕ) (l : 32 ≤ i) (r : 8*q ≤ i) (a : k i ≤ q) (y : ℕ) :
    G V i y - op (A V i) (rho q) y ≤ fee 500 i * SyracuseSmooth.err (k i) := by
  have e := (abs_le.mp (mix (form V i) r (by unfold k; omega : 1 ≤ k i) a y)).1
  change _ ≤ op (A V i) (rho q) y - G V i y at e
  linarith only [e]

theorem fill (V i : ℕ) (l : 32 ≤ i) (n : ℕ) (a : n = depth i ∨ n = depth i + 1)
    (y : ℕ) : G V i y - (price (charge 500) i + fee 500 i * ((↑(n-i):ℝ)*(1/2:ℝ)^V)) ≤
      CapMean.value n V y := by
  have t : 8*(n-i) ≤ i ∧ k i ≤ n-i ∧ i+(n-i)=n := by
    unfold depth k at *
    omega
  have e := changeDepth V i (n-i) l t.1 t.2.1 y
  have b := (CapResidual.fill (l:=n-i)
    (show A V i ⊆ cube i V from inter_subset_right) 0 y).trans
      (CapResidual.cost (form V i) (by rw [zero_add]; exact t.1) y)
  rw [zero_add,t.2.2] at b
  unfold CapMean.value
  linarith only [e,b,mix_le 500 i]

theorem mem_D {V i : ℕ} {w : List ℕ} :
    w ∈ D V i ↔ w ∈ good 500 (i+1) ∧ w.take i ∈ A V i := by
  rw [D,mem_filter]

set_option maxRecDepth 4096 in
theorem trim (V i q y : ℕ) (a : 8*(q+1) ≤ i) :
    op (D V i) (rho q) y - op (A V (i+1)) (rho q) y ≤ fee 500 i * (1/2:ℝ)^V := by
  have u := CapResidual.loss (A:=D V i) (E:=A V (i+1)) (l:=1) (V:=V) (m:=i) (P:=A V i)
    (fun w hw => (form V i w hw).1)
    (fun w hw => ⟨(good_words 500 (i+1) w (mem_D.mp hw).1).1,(mem_D.mp hw).2⟩)
    (by
      intro w hw tail
      obtain ⟨g,t⟩ := mem_D.mp hw
      refine mem_inter.mpr ⟨g,mem_cube.mpr ⟨(good_words 500 _ w g).1,?_⟩⟩
      intro z hz
      rw [←List.take_append_drop i w] at hz
      exact (List.mem_append.mp hz).elim
        ((mem_cube.mp (mem_inter.mp t).2).2 z) ((mem_cube.mp tail).2 z)) q y
  simpa only [Nat.cast_one,one_mul] using u.trans (CapResidual.cost (form V i) a y)

set_option maxRecDepth 4096 in
theorem transition (V i : ℕ) (l : 32 ≤ i) (y : ℕ) :
    G V i y - (price (charge 500) i + fee 500 i * (1/2:ℝ)^V) ≤ G V (i+1) y := by
  let q := k (i+1)
  have t : k i ≤ i ∧ 8*(q+(k i+1)) ≤ i-k i ∧ 8*(q+1) ≤ i ∧ k i ≤ q+1 := by
    unfold q k
    omega
  have j := UnitBudgetJoin.join (m:=i-k i) (h:=k i) (A:=A V i) (B:=D V i)
    (P:=good 500 (i-k i)) (D:=center (k i+1))
    (fun a ha => (good_words 500 (i-k i) a ha).1)
    (fun w hw => ⟨(form V i w hw).1.trans (Nat.sub_add_cancel t.1).symm,
      take_good (B:=500) (i:=i) (mem_inter.mp hw).1 (Nat.sub_le _ _)⟩)
    (fun w hw => take_good (B:=500) (i:=i+1) (mem_D.mp hw).1 (by omega))
    (fun w hw => (center_words (k i+1) w hw).1)
    (by
      intro a ha w hw old
      have b := (good_words 500 _ a ha).1
      refine mem_D.mpr ⟨UnitTail.keep t.1 a ha w hw (mem_inter.mp old).1,?_⟩
      have s : (a ++ w).take i = a ++ w.take (k i) := by
        conv => lhs; rw [show i=a.length+k i by omega,List.take_length_add_append]
      rw [s]
      exact old) q y
  have u := j.trans (residual_bound (shape 500 (i-k i)) t.2.1 y)
  have e := changeDepth V i (q+1) l t.2.2.1 t.2.2.2 y
  have v := trim V i q y t.2.2.1
  change _ ≤ op (A V (i+1)) (rho q) y
  linarith only [u,e,v,charge_le 500 i]

#print axioms transition
#print axioms initial
#print axioms fill
#print axioms trim
end
end CapGood
