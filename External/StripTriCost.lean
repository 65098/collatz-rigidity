-- Lean 4.30.0-rc2. All middle levels and all tags are charged together.
import StripTriPeel
namespace StripTriCost
open StripTriStamp StripTriGraph StripGateAvoid StripGateBridge StripTriPeel
open ForestGateFamily ForestGateUniversal Finset Classical
noncomputable section
def poly (n h : ℕ) := 2*h*(tags n).card^3*fee h
def lim (n h a : ℕ) := 2^a/poly n h
def core (n h m k : ℕ) (c : Code) :=
  Classical.choose (peel (lim n h (h-m)) (lim n h (m-k)) (graph n h m k c))
def thin (n h m k : ℕ) (c : Code) := graph n h m k c \ core n h m k c
def drop (n h k : ℕ) :=
  (Ioo k h).biUnion fun m => (codes n).biUnion fun c => thin n h m k c

theorem spec (n h m k c) :
    core n h m k c ⊆ graph n h m k c ∧
    bi (lim n h (h-m)) (lim n h (m-k)) (core n h m k c) ∧
    (thin n h m k c).card ≤ cost (lim n h (h-m)) (lim n h (m-k)) (graph n h m k c) :=
  Classical.choose_spec (peel (lim n h (h-m)) (lim n h (m-k)) (graph n h m k c))

theorem price {n h m k : ℕ} (a : 5000≤n) (u : m<h) (v : k<m) (c : Code) :
    (thin n h m k c).card*poly n h ≤ 2*2^(h-k) := by
  apply (Nat.mul_le_mul_right _ (spec n h m k c).2.2).trans
  rw [cost,add_mul,mul_assoc,mul_assoc,two_mul]
  have t (l) : lim n h l*poly n h ≤ 2^l := Nat.div_mul_le_self _ _
  apply Nat.add_le_add
  · apply (Nat.mul_le_mul (leftCount a u c) (t _)).trans
    rw [← pow_add,show h-m+(m-k)=h-k by omega]
  apply (Nat.mul_le_mul (rightCount a v c) (t _)).trans
  rw [← pow_add,show m-k+(h-m)=h-k by omega]

theorem factors (n : ℕ) : (codes n).card=(tags n).card^3*2^precision n := by
  simp only [codes,card_product,card_range]
  ring

theorem bounded {n h k : ℕ} (a : 5000≤n) :
    (drop n h k).card*poly n h ≤ h*((codes n).card*(2*2^(h-k))) := by
  unfold drop
  apply (Nat.mul_le_mul_right _ card_biUnion_le).trans
  rw [sum_mul]
  apply (sum_le_card_nsmul _ _ ((codes n).card*(2*2^(h-k))) (fun m w => ?_)).trans
  · rw [smul_eq_mul,Nat.card_Ioo]
    exact Nat.mul_le_mul_right _ (by omega)
  obtain ⟨v,u⟩ := mem_Ioo.mp w
  apply (Nat.mul_le_mul_right _ card_biUnion_le).trans
  rw [sum_mul]
  exact (sum_le_card_nsmul _ _ _ (fun c _ => price a u v c)).trans_eq (smul_eq_mul _ _)

theorem safe : admissible drop := by
  intro n a h r k _ _
  have c : 0<(tags n).card := by
    simp only [tags,StripGateFixed.stamps,card_product,card_range,radix]; positivity
  have z : 0<h := by have := r.1;omega
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0<2*h*(tags n).card^3)
  have p := bounded (h:=h) (k:=k) a
  rw [factors] at p
  rw [show (drop n h k).card*fee h*(2*h*(tags n).card^3)=(drop n h k).card*poly n h
    by unfold poly;ring]
  apply p.trans
  rw [pow_add]
  exact le_of_eq (by ring)

theorem inside {n h m k x z v} {c : Code} (b : x∉loss drop h)
    (a : 5000≤n) (p : InBlock h n) (q : InBlock k n) (l : m<h) (s : k<m)
    (e : bridge n h k x z v) (r : c∈codes n) (w : (z,v)∈graph n h m k c) :
    (z,v)∈core n h m k c := by
  by_contra t
  have j : ∃ i, 5000 ≤ i ∧ InBlock h i := ⟨n,a,p⟩
  apply b
  rw [loss,dif_pos j,ForestGateUniversal.unique j.choose_spec.2 p]
  have d : (z,v)∈drop n h k :=
    mem_biUnion.mpr ⟨m,mem_Ioo.mpr ⟨s,l⟩,mem_biUnion.mpr ⟨c,r,mem_sdiff.mpr ⟨w,t⟩⟩⟩
  exact mem_biUnion.mpr ⟨k,mem_filter.mpr ⟨mem_range.mpr (s.trans l),q⟩,
    mem_filter.mpr ⟨e.1,z,v,d,e⟩⟩

#print axioms spec
#print axioms price
#print axioms safe
#print axioms inside
end
end StripTriCost
