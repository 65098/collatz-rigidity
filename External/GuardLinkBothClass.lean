-- Lean 4.30.0-rc2. More than 2^(.09 B) actual pairs at a common clock.
import GuardLinkBothWindow
namespace GuardLinkBothClass
open Clock24 CrossScale Finset Classical GuardLinkBothGood GuardLinkBothWindow
noncomputable section
variable {n B : ℕ}
abbrev Key (B : ℕ) := Fin (2^width B) × Tag B × Tag B
def key (B i : ℕ) : Key B :=
  (⟨_,Nat.mod_lt (2*i/2^(B-width B)) (Nat.two_pow_pos _)⟩,tag B (2*i),tag B (2*i+1))
theorem fee (a : 1000000≤B) :
    Fintype.card (Key B)*2^(90*B/1000)≤2^(B-B/2000+2) := by
  simp only [Key,Tag,Fintype.card_prod,Fintype.card_fin]
  have h := (show B+1≤B+2 by omega).trans (small a)
  have l := Nat.mul_le_mul_right (2^pad B) h
  apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul l l))).trans
  simp only [←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by unfold width pad;omega)
theorem pick (a : 1000000≤n+1) :
    ∃ V⊆pairs n,2^(90*(n+1)/1000)<V.card ∧ ∀ i∈V,∀ j∈V,key (n+1) i=key (n+1) j := by
  let F := fun z => (pairs n).filter (fun i => key (n+1) i=z)
  suffices ∃ z,2^(90*(n+1)/1000)<(F z).card by
    obtain ⟨z,h⟩ := this
    exact ⟨_,filter_subset ..,h,fun _ I _ J => (mem_filter.mp I).2.trans (mem_filter.mp J).2.symm⟩
  by_contra! h
  have q : pairs n ⊆ univ.biUnion F := fun i I =>
    mem_biUnion.mpr ⟨_,mem_univ _,mem_filter.mpr ⟨I,rfl⟩⟩
  apply (many a).not_ge
  apply le_trans _ (fee a)
  rw [←card_univ,←smul_eq_mul]
  exact (card_le_card q).trans (card_biUnion_le.trans (sum_le_card_nsmul _ _ _ (fun z _ => h z)))

def X (B i : ℕ) := 2*i+2^B
def Match (B x y : ℕ) := run x B=run y B ∧ odds x B=odds y B
theorem joint (a : 1000000≤n+1) {i j : ℕ} (I : i∈pairs n) (J : j∈pairs n)
    (e : key (n+1) i=key (n+1) j) :
    Match (n+1) (X (n+1) i) (X (n+1) j) ∧ Match (n+1) (X (n+1) i+1) (X (n+1) j+1) := by
  let B := n+1
  let L := 2^(B-width B)
  have f (k) (K : k∈pairs n) : (key B k).1.val=2*k/L := by
    have l : 2*k<2^B := (mem_filter.mp K).2.1.1
    apply Nat.mod_eq_of_lt
    apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
    rw [←pow_add,Nat.add_sub_of_le (by unfold width;omega : width B≤B)]
    exact l
  have r := congrArg (fun u : Key B => u.1.val) e
  change (key B i).1.val=(key B j).1.val at r
  rw [f i I,f j J] at r
  have h := Nat.mod_add_div (2*i) L
  rw [r] at h
  have := Nat.mod_add_div (2*j) L
  have l := Nat.mod_lt (2*i) (by unfold L;positivity : 0<L)
  have m := Nat.mod_lt (2*j) (by unfold L;positivity : 0<L)
  have u := (mem_filter.mp I).2
  have v := (mem_filter.mp J).2
  have p : 2*i≤2*j+2^(n+1-width (n+1)) := by change 2*i≤2*j+L;omega
  have q : 2*j≤2*i+2^(n+1-width (n+1)) := by change 2*j≤2*i+L;omega
  refine ⟨lock a u.1 v.1 (congrArg (fun u : Key B => u.2.1) e) p q,?_⟩
  unfold X
  rw [add_right_comm (2*i),add_right_comm (2*j)]
  exact lock a u.2 v.2 (congrArg (fun u : Key B => u.2.2) e) (by omega) (by omega)
#print axioms joint
#print axioms pick
end
end GuardLinkBothClass
