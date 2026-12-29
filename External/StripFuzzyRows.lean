-- Lean 4.30.0-rc2. Retain every row in a large neighbourhood in each column / arm.
import StripFuzzyExtra
namespace StripFuzzyRows
open GuardLinkScale GuardDualTable GuardDualSlope ForestGateFamily ForestLateScale
open StripFuzzyExtra StripFuzzySpan Finset Classical
noncomputable section
variable {n : ℕ} {S U : Finset ℕ} {D : ℕ → Data n}

abbrev Label (n : ℕ) := Col n × Bool × ℕ
def mark (F : Data n) (j : Col n) (b : Bool) : Label n :=
  (j,b,out F j b / reach n)
def uses (F : Data n) (q : Label n) := mark F q.1 q.2.1=q
def marks (F : Data n) := (univ : Finset (Col n × Bool)).image fun p => mark F p.1 p.2
def pool (S : Finset ℕ) (D : ℕ → Data n) := S.biUnion fun i => marks (D i)
def near (S : Finset ℕ) (D : ℕ → Data n) (q : Label n) := S.filter fun i => uses (D i) q
def mass (n : ℕ) := 2^(45*height n/100)
def Rich (S : Finset ℕ) (D : ℕ → Data n) :=
  ∀ i∈S,∀ j b,mass n<(near S D (mark (D i) j b)).card

theorem peel (S : Finset ℕ) (D : ℕ → Data n) :
    ∃ U⊆S, Rich U D ∧ S.card≤U.card+(pool S D).card*(mass n+1) := by
  let cost := fun W => (S \ W).card+(pool W D).card*(mass n+1)
  obtain ⟨U,u,m⟩ := exists_min_image S.powerset cost ⟨S,mem_powerset.mpr Subset.rfl⟩
  have sub := mem_powerset.mp u
  have bound := m S (mem_powerset.mpr Subset.rfl)
  simp only [cost,Finset.sdiff_self,card_empty,zero_add,card_sdiff_of_subset sub] at bound
  refine ⟨U,sub,?_,by omega⟩
  intro i v j b
  let q := mark (D i) j b
  let V := near U D q
  let W := U \ V
  have vs : V⊆U := filter_subset ..
  have ws : W⊆U := sdiff_subset
  have y : q∈pool U D := mem_biUnion.mpr ⟨i,v,mem_image.mpr ⟨(j,b),mem_univ _,rfl⟩⟩
  have p : pool W D ⊆ (pool U D).erase q := by
    intro z h
    obtain ⟨k,w,t⟩ := mem_biUnion.mp h
    refine mem_erase.mpr ⟨?_,mem_biUnion.mpr ⟨k,ws w,t⟩⟩
    intro e
    obtain ⟨r,_,g⟩ := mem_image.mp t
    apply (mem_sdiff.mp w).2
    apply mem_filter.mpr
    refine ⟨ws w,?_⟩
    rw [← e,← g];rfl
  have c : (pool W D).card+1≤(pool U D).card := by
    have := card_le_card p
    rw [card_erase_of_mem y] at this
    have := card_pos.mpr (show (pool U D).Nonempty from ⟨q,y⟩);omega
  have s := m W (mem_powerset.mpr (ws.trans sub))
  have z := Nat.mul_le_mul_right (mass n+1) c
  rw [Nat.succ_mul] at z
  unfold cost at s
  rw [card_sdiff_of_subset sub,card_sdiff_of_subset (ws.trans sub)] at s
  have w : W.card = U.card-V.card := card_sdiff_of_subset vs
  have := card_le_card vs
  have := card_le_card sub
  change mass n<V.card
  omega

theorem cover (g : ForestLateTable.Kept S D) :
    (pool S D).card ≤ (n+1)*2*(2^(51*height n/100)+1) := by
  let N := 2^(51*height n/100)
  let A := (univ : Finset (Col n)) ×ˢ ((univ : Finset Bool) ×ˢ range (N+1))
  have h : pool S D ⊆ A := by
    intro q e
    obtain ⟨i,u,z⟩ := mem_biUnion.mp e
    obtain ⟨⟨j,b⟩,_,rfl⟩ := mem_image.mp z
    obtain ⟨_,_,f,p,_⟩ := (StripTriGraph.ok (ForestLateTable.source g u)).2 j
    have l : out (D i) j b ≤ 2^height n := by cases b;exact f.2.1;exact p.2.1
    have t : 2^height n ≤ N*reach n := by
      unfold N reach StripFuzzyBand.radius
      rw [← pow_add];exact Nat.pow_le_pow_right (by decide) (by unfold cut last;omega)
    exact mem_product.mpr ⟨mem_univ _,mem_product.mpr
      ⟨mem_univ _,mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_of_le_mul (l.trans (t.trans_eq (mul_comm _ _)))))⟩⟩
  apply (card_le_card h).trans
  simp only [A,N,Col,card_product,card_univ,Fintype.card_fin,Fintype.card_bool,card_range,mul_assoc]
  exact le_rfl

theorem cost (a : 2^128≤n) (g : ForestLateTable.Kept S D) :
    (pool S D).card*(mass n+1)≤2^(97*height n/100) := by
  have z : n+4≤height n/100 := by
    rw [Nat.le_div_iff_mul_le (by decide : 0<100),height,Nat.le_div_iff_mul_le (by decide : 0<10)]
    have l : 1000≤n := by omega
    clear a
    obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le l;ring_nf;omega
  have step (d : ℕ) : 2^d+1≤2^(d+1) := by rw [pow_succ];have := Nat.two_pow_pos d;omega
  apply (Nat.mul_le_mul_right _ (cover g)).trans
  apply (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right 2
    (Nat.lt_two_pow_self : n+1<2^(n+1)).le) (step _)) (step _)).trans
  rw [← pow_succ,← pow_add,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

#print axioms peel
#print axioms cover
#print axioms cost
end
end StripFuzzyRows
