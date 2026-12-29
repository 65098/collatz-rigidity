import StreamCost
namespace StreamFlow
open Finset Classical CrossScale StreamEdge StreamCost SyracuseSmooth
noncomputable section
variable {k b m : ℕ} {S A B R Z : Finset ℕ}

theorem collect (p : ∀ x ∈ B, 0<x) (g : ∀ x ∈ A, T x ∈ B) :
    ∑ x ∈ A, edge x ≤ ∑ y ∈ B, mass y := by
  rw [←sum_fiberwise_of_maps_to (g:=T) (t:=B) g]
  exact sum_le_sum fun y v => incoming (p y v) (fun x u => (mem_filter.mp u).2)

theorem balance (q : 1≤k) (h : ∀ x ∈ S, 2^(4*k) ≤ x)
    (p : ∀ z ∈ Z, 0<z) (g : ∀ x ∈ S, T x ∈ S ∪ Z)
    (a : ∀ x ∈ A, x ∉ S ∧ T x ∈ S) :
    ∑ x ∈ A, edge x ≤ ∑ z ∈ Z, mass z + tail k := by
  have d : Disjoint A S := disjoint_left.mpr fun x v => (a x v).1
  have f : ∀ y ∈ S ∪ Z, 0<y := by
    intro y u
    rcases mem_union.mp u with r|r
    · exact (Nat.two_pow_pos _).trans_le (h y r)
    exact p y r
  have l : ∀ x ∈ A ∪ S, T x ∈ S ∪ Z := by
    intro x u
    rcases mem_union.mp u with r|r
    · exact mem_union_left _ (a x r).2
    exact g x r
  have e := collect f l
  rw [sum_union d] at e
  have t : 0 ≤ ∑ y ∈ S ∩ Z, mass y :=
    sum_nonneg fun y _ => div_nonneg (pos ..) (by positivity)
  have c := budget q h
  unfold delta at c
  rw [sum_sub_distrib] at c
  have v : (∑ x ∈ S ∪ Z, mass x)+(∑ x ∈ S ∩ Z, mass x)=(∑ x ∈ S, mass x)+(∑ x ∈ Z, mass x) := sum_union_inter
  linarith only [c,t,e,v]

def supply (R : Finset ℕ) := ∑ x ∈ R, edge (2*x)

theorem source (q : 1≤k) (h : ∀ x ∈ S, 2^(4*k) ≤ x)
    (p : ∀ z ∈ Z, 0<z) (g : ∀ x ∈ S, T x ∈ S ∪ Z)
    (a : ∀ x ∈ R, x ∈ S ∧ 2*x ∉ S) :
    supply R ≤ ∑ z ∈ Z, mass z + tail k := by
  let A := R.image (fun x => 2*x)
  have y : ∀ x ∈ A, x ∉ S ∧ T x ∈ S := by
    intro x m
    obtain ⟨v,j,rfl⟩ := mem_image.mp m
    exact ⟨(a v j).2,by simpa [T] using (a v j).1⟩
  have u := balance q h p g y
  unfold A at u
  rwa [sum_image (by intro i _ j _ w;dsimp at w;omega)] at u

theorem ends (r : 8 ≤ b) (z : Z ⊆ Ico (2^b) (2^(b+1))) (a : 1≤m) :
    ∑ x ∈ Z, mass x ≤ 3^m*((Z.card:ℝ)/2^b) + 4*err m := by
  let s := b/4+2
  have d : 3^s ≤ 2^(b+1) := by
    apply (Nat.pow_le_pow_left (by decide : 3 ≤ 2^2) s).trans
    rw [←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by unfold s;omega)
  have u := smooth d (fun x j => (mem_Ico.mp (z j)).2.le) a
  have f (x) (j : x ∈ Z) : mass x ≤ (3:ℝ)^s*SyracuseBalance.P s x / 2^b := by
    obtain ⟨l,h⟩ := mem_Ico.mp (z j)
    have q : 0<x := (Nat.two_pow_pos _).trans_le l
    have y := (Nat.le_log2 q.ne').mpr l
    have t := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp ((Nat.log2_self_le q.ne').trans_lt h)
    have o : depth x=s := by unfold depth band s;omega
    rw [mass,o]
    exact div_le_div_of_nonneg_left (pos ..) (by positivity)
      (by exact_mod_cast l : (2:ℝ)^b ≤ x)
  apply (sum_le_sum f).trans
  rw [←sum_div]
  apply (div_le_div_of_nonneg_right u (by positivity)).trans
  rw [pow_succ]
  exact le_of_eq (by field_simp;ring)
#print axioms source
#print axioms ends
end
end StreamFlow
