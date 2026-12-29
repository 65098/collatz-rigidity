import RecordBound
import CapVirtual

/-! Active prefixes and stopped leaves in a finite inverse-word antichain. -/
namespace RecordAntichain
open Finset UnitWord RecordBound UnitBudget UnitBudgetWords StreamEdge
noncomputable section

def free (A : Finset (List ℕ)) : Prop :=
  ∀ u ∈ A, ∀ v ∈ A, u <+: v → u=v

def valid (A : Finset (List ℕ)) : Prop :=
  ∀ w ∈ A, (∀ z ∈ w, 0<z) ∧ slow 0 w

def level (A : Finset (List ℕ)) (i : ℕ) :=
  (A.filter fun w => i ≤ w.length).image (List.take i)

def leaves (A : Finset (List ℕ)) (i : ℕ) := A.filter fun w => w.length=i

def frozen (A : Finset (List ℕ)) (y i : ℕ) :=
  ∑ j ∈ range i, op (leaves A j) (rho (k j)) y

variable {A : Finset (List ℕ)}

theorem shape (a : valid A) (i : ℕ) : admissible i (level A i) := by
  intro w hw
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hw
  obtain ⟨r,b⟩ := mem_filter.mp hv
  obtain ⟨p,s⟩ := a v r
  refine ⟨List.length_take_of_le b,fun z hz => p z (List.mem_of_mem_take hz),?_⟩
  intro j hj
  rw [List.length_take_of_le b] at hj
  rw [List.take_take,min_eq_left hj]
  exact s j (hj.trans b)

theorem stopped (A : Finset (List ℕ)) (i : ℕ) : leaves A i ⊆ level A i := by
  intro w hw
  obtain ⟨m,e⟩ := mem_filter.mp hw
  exact mem_image.mpr ⟨w,mem_filter.mpr ⟨m,e.ge⟩,List.take_of_length_le e.le⟩

theorem advance (p : free A) (a : valid A) {i : ℕ} (l : 32 ≤ i) (y : ℕ) :
    op (level A (i+1)) (rho (k (i+1))) y + op (leaves A i) (rho (k i)) y ≤
      op (level A i) (rho (k i)) y + RecordBound.loss i := by
  let P := (level A (i+1)).image (List.take i)
  have info (w) (hw : w ∈ P) : ∃ v ∈ A, i+1 ≤ v.length ∧ v.take i=w := by
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hw
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
    obtain ⟨r,b⟩ := mem_filter.mp hv
    exact ⟨v,r,b,by rw [List.take_take,min_eq_left (by omega)]⟩
  have dis : Disjoint P (leaves A i) := by
    apply disjoint_left.mpr
    intro w hw hm
    obtain ⟨v,r,b,e⟩ := info w hw
    obtain ⟨m,t⟩ := mem_filter.mp hm
    have u := p w m v r (List.prefix_iff_eq_take.mpr (by rw [t,e]))
    rw [u] at t
    omega
  have sub : P ∪ leaves A i ⊆ level A i := by
    apply union_subset _ (stopped A i)
    intro w hw
    obtain ⟨v,r,b,e⟩ := info w hw
    exact mem_image.mpr ⟨v,mem_filter.mpr ⟨r,by omega⟩,e⟩
  have t := UnitBudgetCut.subset sub (k i) y
  rw [op,sum_union dis] at t
  have u := prefix_bound (fun w hw => (shape a (i+1) w hw).1) (k (i+1)) y
  rw [Nat.add_comm (k (i+1))] at u
  have g := u.trans (RecordBound.advance (shorten (shape a (i+1))) l y)
  change op P _ _ + op (leaves A i) _ _ ≤ _ at t
  change _ ≤ op P _ _ + _ at g
  linarith only [g,t]

def budget := 33*(2:ℝ)^33 + ∑' i, RecordBound.loss i
def C := budget / UnitUniform.eta

theorem C_pos : 0 < C := by
  have a : 0 ≤ ∑' i, RecordBound.loss i := tsum_nonneg RecordBound.nonneg
  exact div_pos (add_pos_of_pos_of_nonneg (by norm_num) a) UnitUniform.eta_pos

theorem ledger (p : free A) (a : valid A) {i : ℕ} (l : 32 ≤ i) (y : ℕ) :
    frozen A y i + op (level A i) (rho (k i)) y ≤
      33*(2:ℝ)^33 + ∑ j ∈ range i, RecordBound.loss j := by
  induction i, l using Nat.le_induction with
  | base =>
    have b : frozen A y 32 ≤ 32*(2:ℝ)^33 := by
      have u : frozen A y 32 ≤ ∑ _j ∈ range 32, (2:ℝ)^33 := by
        apply sum_le_sum
        intro j hj
        exact (UnitBudgetCut.subset (stopped A j) (k j) y).trans
          (RecordBound.small (shape a j) (mem_range.mp hj).le y)
      simpa using u
    have w := RecordBound.small (shape a 32) le_rfl y
    apply le_trans _ (le_add_of_nonneg_right (sum_nonneg (fun j _ => RecordBound.nonneg j)))
    linarith only [b,w]
  | succ i hi ih =>
    rw [frozen,sum_range_succ,sum_range_succ]
    unfold frozen at ih
    linarith only [ih,advance p a hi y]

theorem paid (p : free A) (a : valid A) (i y : ℕ) (l : 32 ≤ i) :
    frozen A y i ≤ budget := by
  have b : 0 ≤ op (level A i) (rho (k i)) y :=
    sum_nonneg fun w _ => UnitBudgetCut.positive _ _ _
  exact (le_add_of_nonneg_right b).trans ((ledger p a l y).trans
    (add_le_add le_rfl (RecordBound.paid.sum_le_tsum _ (fun j _ => RecordBound.nonneg j))))

theorem mass {y : ℕ} (p : free A)
    (a : ∀ w ∈ A, legal y w ∧ slow 0 w ∧ endpoint y w % 3 ≠ 0) :
    (∑ w ∈ A, factor w.length w.sum) ≤ C := by
  let N := A.sup List.length + 32
  have v : valid A := fun w hw => ⟨CapVirtual.positive (a w hw).1,(a w hw).2.1⟩
  have h (w) (hw : w ∈ A) : w.length ∈ range N := by
    have b := le_sup (f:=List.length) hw
    exact mem_range.mpr (by unfold N;omega)
  rw [C,le_div_iff₀ UnitUniform.eta_pos,sum_mul]
  refine le_trans ?_ (paid p v N y (by unfold N; omega))
  rw [←sum_fiberwise_of_maps_to (g:=List.length) h]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro w hw
  obtain ⟨m,_⟩ := mem_filter.mp hw
  rw [kernel,if_pos (a w m).1]
  exact mul_le_mul_of_nonneg_left (UnitUniform.floor _ _ (a w m).2.2) (factor_pos ..).le

#print axioms C_pos
#print axioms ledger
#print axioms paid
#print axioms mass
#print axioms advance
end
end RecordAntichain
