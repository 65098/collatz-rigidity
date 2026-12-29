-- Lean 4.30.0-rc2. Sparse prefix and disjoint online observation windows.
import IslandPortPrefix
import IslandPortThin
namespace IslandPortJointFresh
open IslandPortMulti IslandPortSubgrid ForestPairs Classical
noncomputable section
variable {h j x w M d L B : ℕ} {D : ℕ → ℕ} {S : Finset ℕ} {I J : ℕ → ℕ → ℕ}
def digit (h W y : ℕ) := y%2^(h+1+W)/2^(h+1)
theorem split {y W : ℕ} (p : y∈DepthPool.pool j) (l : h+W<j)
    (e : y%2^(h+1)=x) :
    digit h W y∈hits h W x ∧ y%2^(h+1+W)=x+2^(h+1)*digit h W y := by
  have a := Nat.mod_add_div (y%2^(h+1+W)) (2^(h+1))
  rw [Nat.mod_mod_of_dvd y (pow_dvd_pow 2 (by omega : h+1≤h+1+W)), e] at a
  refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_,j,l,y,p,a.symm⟩,a.symm⟩
  unfold digit
  rw [Nat.div_lt_iff_lt_mul (by positivity),mul_comm,← pow_add]
  exact Nat.mod_lt _ (by positivity)

theorem joint {α : Type*} (parent : x∈IslandPortThin.grove w M d h)
    (g : Grid j L B D S I J) (p : 0<L)
    (late : h+1+ForestSparse.span h+L≤j/16)
    (same : ∀ y∈S, y%2^(h+1)=x)
    (Y : Finset α) (f : ℕ → α) (u : ∀ y∈S, f y∈Y)
    (a : ∀ y∈S, ∀ z∈S, f y=f z → (∀ i<B, top I J y i=top I J z i) →
      ∀ i<B, y%2^(top I J y i-L)=z%2^(top I J y i-L) →
      |val D I J y i-val D I J z i|<1/2^L) :
    (h.log2+1)*S.card*2^(B*L) ≤ Y.card*(j+2).choose B*2^(j-h) := by
  let W := ForestSparse.span h
  have t : h+W<j := by unfold W; omega
  have v (y) (q : y∈S) := split (g.1 q) t (same y q)
  have s : S ⊆ Finset.range (2^(j+1)) := g.1.trans (GuardBloomCost.fitsPool j)
  obtain ⟨_,_,b,_,P,O⟩ := g
  have r := IslandPortPrefix.multi (m:=h+1+W) (B:=B) (n:=B) (I:=I) (J:=J) (D:=D) p s
    (by
      intro y q i l
      obtain ⟨e,f,c,_⟩ := P y q i l
      have := (Finset.mem_Icc.mp (b i l)).1
      have := StripSigned.floor e
      exact ⟨e,f,by omega,by unfold top W;omega⟩) O
    (by
      intro y q
      have e : good I J L y B=Finset.range B := by
        apply Finset.filter_true_of_mem
        intro i l
        exact (P y q i (Finset.mem_range.mp l)).2.2.2.2
      rw [e,Finset.card_range]) (by omega)
    ((hits h W x) ×ˢ Y) (fun y => (digit h W y,f y))
    (fun y q => Finset.mem_product.mpr ⟨(v y q).1,u y q⟩)
    (fun y q z l e => by rw [(v y q).2,(v z l).2,(Prod.mk.inj e).1])
    (fun y q z l e all i b _ => a y q z l (Prod.mk.inj e).2 all i b)
  rw [Finset.card_product] at r
  apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos (h+1+W))
  calc
    _ = (h.log2+1)*(S.card*2^(h+1+W+B*L)) := by rw [pow_add 2 (h+1+W)];ring
    _ ≤ _ := Nat.mul_le_mul_left _ r
    _ = ((h.log2+1)*(hits h W x).card)*(Y.card*(j+2).choose B*2^(j+1)) := by ring
    _ ≤ 2^W*(Y.card*(j+2).choose B*2^(j+1)) :=
      Nat.mul_le_mul_right _ (IslandPortThin.scarce parent).le
    _ = _ := by
      have e : j+1=(j-h)+(h+1) := by omega
      rw [pow_add 2 (h+1) W,show 2^(j+1)=2^(j-h)*2^(h+1) by rw [← pow_add,e]]
      ring
#print axioms joint
end
end IslandPortJointFresh
