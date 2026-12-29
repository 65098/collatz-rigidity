-- Lean 4.30.0-rc2. Fixed nested low prefixes, with opposite arms in the key.
import StripGateDual
namespace StripGateOverlap
open StripGateDual StripGateClock StripGatePixel GuardSourceTower ForestLiveRate
open ForestGateFamily Finset Classical
noncomputable section

theorem overlap {h k w : ℕ} (a : k<h) (b : h-k≤w) (c : w≤k+1) (y : ℕ) :
    digit h w y % 2^(w-(h-k)) = digit k w (prefixAt y k) / 2^(h-k) := by
  unfold digit prefixAt
  rw [Nat.div_div_eq_div_mul, ← pow_add, show k+1-w+(h-k)=h+1-w by omega]
  symm
  conv_lhs => arg 1;arg 2;rw [show k+1=h+1-w+(w-(h-k)) by omega,pow_add]
  rw [Nat.mod_mul_right_div_self]

theorem highs {h k w : ℕ} (a : k<h) (b : h-k≤w) (c : w≤k+1) (y : ℕ) :
    digit h w y / 2^(w-(h-k)) = y/2^(k+1) := by
  unfold digit
  rw [Nat.div_div_eq_div_mul,← pow_add,show h+1-w+(w-(h-k))=k+1 by omega]

def link (h k b w y : ℕ) (u : ℕ × ℕ) :=
  ∃ p r s t, twin h b w y p r ∧ twin k b w (prefixAt y k) s t ∧ u=(p/2^(w-(h-k)),t)

theorem lock {h k b w y p r s t : ℕ} (a : k<h) (l : h-k≤w)
    (v : valid h b w) (z : valid k b w) (m : y∈both h) (g : prefixAt y k∈both k)
    (e : twin h b w y p r) (f : twin k b w (prefixAt y k) s t) :
    ∃ i≤1, ∃ j≤2, ∃ i'≤1, ∃ j'≤2,
      p-i=r-j ∧ s-i'=t-j' ∧ (r-j)%2^(w-(h-k))=(s-i')/2^(h-k) := by
  have A := pinBoth m v e
  have B := pinBoth g z f
  let x := digit h w y
  let u := digit k w (prefixAt y k)
  refine ⟨p-x,by unfold x;omega,r-x,by unfold x;omega,
    s-u,by unfold u;omega,t-u,by unfold u;omega,?_,?_,?_⟩
  · unfold x;omega
  · unfold u;omega
  rw [show r-(r-x)=x by unfold x;omega,show s-(s-u)=u by unfold u;omega]
  exact overlap a l (by unfold valid span at z;omega) y

def scope (h k b w : ℕ) (A : Finset (ℕ × ℕ)) :=
  (both h).filter fun y => prefixAt y k ∈ both k ∧ ∃ u∈A, link h k b w y u

theorem count {h k b w : ℕ} (a : k<h) (l : h-k≤w)
    (v : valid h b w) (z : valid k b w) (A : Finset (ℕ × ℕ)) :
    (scope h k b w A).card ≤ 6*A.card*(livePool (k-w)).card := by
  let S := scope h k b w A
  have c : w≤k := by unfold valid span at z;omega
  have pick (y) (f : y∈S) : ∃ u∈A, link h k b w y u := (mem_filter.mp f).2.2
  choose! U H using pick
  let code := fun y => (U y, (U y).1-y/2^(k+1), (U y).2-digit k w (prefixAt y k))
  let V := A ×ˢ (range 2 ×ˢ range 3)
  have width : V.card=6*A.card := by
    rw [show V=A ×ˢ (range 2 ×ˢ range 3) from rfl,card_product,card_product,card_range,card_range]
    ring
  have key (y) (f : y∈S) : code y ∈ V ∧
      (code y).1.1-(code y).2.1=y/2^(k+1) ∧
      (code y).1.2-(code y).2.2=digit k w (prefixAt y k) := by
    obtain ⟨m,g,_⟩ := mem_filter.mp f
    obtain ⟨p,r,s,t,e,q,d⟩ := (H y f).2
    have B := pinBoth g z q
    have L := pinBoth m v e
    have lo := Nat.div_le_div_right (c:=2^(w-(h-k))) L.1
    have hi := Nat.div_le_div_right (c:=2^(w-(h-k))) (L.2.1.trans
      (Nat.add_le_add_left (show 1≤2^(w-(h-k)) from Nat.two_pow_pos _) _))
    rw [Nat.add_div_right _ (Nat.two_pow_pos _),highs a l (by omega)] at hi
    rw [highs a l (by omega)] at lo
    have yp := Nat.zero_le (y/2^(k+1))
    refine ⟨mem_product.mpr ⟨(H y f).1,mem_product.mpr ⟨mem_range.mpr ?_,mem_range.mpr ?_⟩⟩,?_,?_⟩ <;>
      simp only [code,d] <;> omega
  rw [← width,← card_product]
  apply card_le_card_of_injOn (fun y => (code y,prefixAt y k%2^(k-w+1)))
  · intro y f
    have g := (mem_filter.mp (mem_filter.mp f).2.1).1
    have r := (mem_filter.mp (edgeOf g)).2.2
    exact mem_product.mpr ⟨(key y f).1,mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (Nat.two_pow_pos _)),
      SummitResidue.project (OrbitBoundary.disjoint r.1 r.2 _ _)⟩⟩
  intro y m t g e
  have same : code y=code t := congrArg Prod.fst e
  have r : prefixAt y k%2^(k-w+1)=prefixAt t k%2^(k-w+1) := congrArg Prod.snd e
  obtain ⟨_,A1,A2⟩ := key y m
  rw [same,(key t g).2.1] at A1
  rw [same,(key t g).2.2] at A2
  unfold digit at A2
  rw [show k+1-w=k-w+1 by omega] at A2
  have s := Nat.mod_add_div (prefixAt y k) (2^(k-w+1))
  rw [r,← A2,Nat.mod_add_div] at s
  unfold prefixAt at s
  have d := Nat.mod_add_div y (2^(k+1))
  rw [← s,← A1,Nat.mod_add_div] at d
  exact d.symm

#print axioms overlap
#print axioms lock
#print axioms count
end
end StripGateOverlap
