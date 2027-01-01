import Q3Column
import Mathlib.Algebra.Order.BigOperators.Group.Finset
namespace Q3Column
open Finset
variable {I : Type} [Fintype I] [DecidableEq I]
abbrev Counts (h : I → ℕ) := ∀ i, Fin (h i + 1)
abbrev Choice (h : I → ℕ) := ∀ i, ↥((range (h i)).powerset)
def slack (h : I → ℕ) (k : Counts h) := ∑ i, (k i).val*(h i-(k i).val)
def floorVal (h a : I → ℕ) (k : Counts h) :=
  ∑ i, (a i * (k i).val + base (k i).val)
def encode (q : I → ℕ) (k : I → ℕ) (j : ℕ) :=
  (∏ i, (q i)^(k i)) * 3^j
def val (h a q : I → ℕ) (x : Choice h) :=
  ∏ i, ∏ j ∈ (x i).val, q i * 3^(a i+j)
def distinct (h a q : I → ℕ) :=
  (univ.image (val h a q)).card
def pack (h a q : I → ℕ) (z : Σ k : Counts h, Fin (slack h k + 1)) :=
  encode q (fun i => (z.1 i).val) (floorVal h a z.1 + z.2.val)
omit [Fintype I] in
theorem allocate (f : I → ℕ) (s : Finset I) (t : ℕ) (ht : t ≤ ∑ i ∈ s, f i) :
    ∃ u : I → ℕ, (∀ i, u i ≤ f i) ∧ ∑ i ∈ s, u i = t := by
  induction s using Finset.induction_on generalizing t with
  | empty =>
    simp at ht
    exact ⟨fun _ => 0, by simp [ht]⟩
  | @insert i s hi ih =>
    rw [sum_insert hi] at ht
    obtain ⟨u,b,e⟩ := ih (t-f i) (by omega)
    refine ⟨fun j => if j=i then min t (f i) else u j, ?_, ?_⟩
    · intro j
      by_cases p : j=i
      · simp [p]
      · simpa [p] using b j
    · rw [sum_insert hi,if_pos rfl]
      have Eq : (∑ j ∈ s, if j=i then min t (f i) else u j) = ∑ j ∈ s, u j :=
        sum_congr rfl fun j hj => if_neg (by intro l; subst j; contradiction)
      rw [Eq,e]
      omega

omit [DecidableEq I] in
theorem value (h a q : I → ℕ) (x : Choice h) :
    val h a q x = encode q (fun i => (x i).val.card)
      (∑ i, (a i * (x i).val.card + ∑ j ∈ (x i).val, j)) := by
  unfold val encode
  simp only [prod_mul_distrib,prod_const,Finset.prod_pow_eq_pow_sum]
  congr 2
  apply sum_congr rfl
  intro i _
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_comm]

theorem tables (h a q : I → ℕ) :
    univ.image (val h a q) = univ.image (pack h a q) := by
  ext x
  simp only [mem_image, mem_univ,true_and]
  constructor
  · rintro ⟨c,rfl⟩
    let k : Counts h := fun i => ⟨(c i).val.card, Nat.lt_succ_of_le
      ((card_le_card (mem_powerset.mp (c i).property)).trans (card_range _).le)⟩
    let u := fun i => (∑ j ∈ (c i).val, j) - base (k i).val
    have b (i : I) := upper (h i) (k i).val (c i).val (mem_powerset.mp (c i).property) rfl
    have e : (∑ i, u i) ≤ slack h k := by
      refine sum_le_sum fun i _ => ?_
      exact Nat.sub_le_iff_le_add'.mpr (b i).2
    refine ⟨⟨k,⟨_,Nat.lt_succ_of_le e⟩⟩,?_⟩
    rw [value]
    unfold pack floorVal
    simp only [←sum_add_distrib]
    congr 1
    apply sum_congr rfl
    intro i _
    change a i * (k i).val + base (k i).val + u i = a i * (k i).val + _
    rw [add_assoc,Nat.add_sub_of_le (b i).1]
  · rintro ⟨⟨k,t⟩,rfl⟩
    obtain ⟨u,b,e⟩ := allocate (fun i => (k i).val*(h i-(k i).val)) univ t.val
      (Nat.le_of_lt_succ t.isLt)
    choose c s l f using fun i => attain (h i) (k i).val (Nat.le_of_lt_succ (k i).isLt) (u i) (b i)
    refine ⟨fun i => ⟨c i,mem_powerset.mpr (s i)⟩,?_⟩
    rw [value]
    unfold pack floorVal
    simp only [l,f,←e,←sum_add_distrib,add_assoc]

def Separated (q : I → ℕ) : Prop :=
  ∀ (u v : I → ℕ) (s t : ℕ), encode q u s = encode q v t → u = v ∧ s = t

theorem exactCount (h a q : I → ℕ) (hq : Separated q) :
    distinct h a q = ∑ k : Counts h, (slack h k + 1) := by
  have inj : Function.Injective (pack h a q) := by
    rintro ⟨u,s⟩ ⟨v,t⟩ p
    unfold pack at p
    obtain ⟨e,f⟩ := hq _ _ _ _ p
    have eq : u=v := funext fun i => Fin.ext (congrFun e i)
    subst v
    have z : s=t := Fin.ext (Nat.add_left_cancel f)
    subst t
    rfl
  unfold distinct
  rw [tables,card_image_of_injective _ inj,card_univ,Fintype.card_sigma]
  simp
end Q3Column
#print axioms Q3Column.exactCount
#print axioms Q3Column.tables
