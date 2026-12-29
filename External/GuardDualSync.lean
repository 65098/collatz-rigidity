-- Lean 4.30.0-rc2. Simultaneously synchronize all 4 clocks and the full layer table.
import GuardDualTable
namespace GuardDualSync
open GuardDualTable ForestGateFamily ForestGateUniversal ForestDualTriple ForestDualGate
open GateTest Finset Classical Filter ForestDualRows IslandPortDigitAfter
noncomputable section
variable {n : ℕ}
abbrev Slot (n : ℕ) := Fin (M n)
abbrev Code (n : ℕ) := Fin (n+1) → Slot n × Slot n × Slot n × Slot n × Slot n
def key (D : Data n) : Code n :=
  let f := fun v => (⟨v%M n,Nat.mod_lt _ (by unfold M;omega)⟩ : Slot n)
  fun j => (f (D.h j),f (D.m j),f (D.t j),f (o D j),f (p D j))
def same (D F : Data n) := ∀ j, D.h j=F.h j ∧ D.m j=F.m j ∧ D.t j=F.t j ∧
    o D j=o F j ∧ p D j=p F j
theorem decode {D F : Data n} (d : Ok D) (f : Ok F) (e : key D=key F) : same D F := by
  intro j
  let vals := fun (x : Slot n × Slot n × Slot n × Slot n × Slot n) =>
    (x.1.val,x.2.1.val,x.2.2.1.val,x.2.2.2.1.val,x.2.2.2.2.val)
  have get (D : Data n) (d : Ok D) :
      vals (key D j)=(D.h j,D.m j,D.t j,o D j,p D j) := by
    obtain ⟨⟨_,l⟩,_,_,_,a,b,_⟩ := d.2 j
    have u : D.m j<M n := by unfold M;omega
    have v : D.t j<M n := by unfold M;omega
    exact Prod.ext (Nat.mod_eq_of_lt (by unfold M;omega)) (Prod.ext
      (Nat.mod_eq_of_lt u) (Prod.ext (Nat.mod_eq_of_lt v) (Prod.ext
        (Nat.mod_eq_of_lt ((ForestGateFiber.oddCount _ _).trans_lt u))
        (Nat.mod_eq_of_lt ((ForestGateFiber.oddCount _ _).trans_lt v)))))
  have h := get D d
  rw [e,get F f] at h
  simpa only [Prod.mk.injEq] using h.symm
def cost (n : ℕ) := M n^(5*(n+1))
theorem size (n : ℕ) : Fintype.card (Code n)=cost n := by
  simp only [Code,Slot,Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,cost,pow_mul]
  ring_nf

def Matrix (S : Finset ℕ) (D : ℕ → Data n) :=
  (∀ i∈S, Ok (D i)) ∧ (∀ i∈S,∀ k∈S,same (D i) (D k)) ∧
  (∀ i∈S,∀ k∈S,i≠k → apart (D i) (D k))
theorem extract {N : ℕ} (a : Triple n N) :
    ∃ (S : Finset ℕ) (D : ℕ → Data n), Matrix S D ∧ N≤S.card*cost n := by
  obtain ⟨D,h,q⟩ := table a
  let V := fun c => (range N).filter (fun i => key (D i)=c)
  letI : Nonempty (Slot n) := ⟨⟨0,by unfold M;omega⟩⟩
  obtain ⟨c,_,b⟩ := exists_max_image univ (fun r => (V r).card) univ_nonempty
  have u {i} (v : i∈V c) := mem_range.mp (mem_filter.mp v).1
  refine ⟨V c,D,⟨fun i v => h _ (u v),fun i v k w =>
    decode (h _ (u v)) (h _ (u w)) ((mem_filter.mp v).2.trans (mem_filter.mp w).2.symm),
    fun i v k w => q _ (u v) _ (u w)⟩,?_⟩
  have sub : range N ⊆ univ.biUnion V := fun i v =>
    mem_biUnion.mpr ⟨_,mem_univ _,mem_filter.mpr ⟨v,rfl⟩⟩
  have z := (card_le_card sub).trans (card_biUnion_le.trans (sum_le_card_nsmul _ _ _ b))
  rwa [card_range,card_univ,size,smul_eq_mul,mul_comm] at z

def fee (n : ℕ) := 6*clock ((n+2)^6)+(clock ((n+2)^6)+4)+clock ((n+2)^6)*(5*(n+1))
theorem budget (a : 2^128≤n) {s : ℕ} (h : groups n≤s*cost n) :
    2^bits n < (s+1)*2^fee n := by
  let c := clock ((n+2)^6)
  have m : M n≤2^c := by
    have t : 7*(n+2)^6 < 2^c := Nat.lt_log2_self
    unfold M;omega
  have u : price n≤2^(c+4) := by
    change 1+M n*2*4≤_
    have := Nat.two_pow_pos c;rw [pow_add];omega
  have v : cost n ≤ 2^(c*(5*(n+1))) := by rw [pow_mul];exact Nat.pow_le_pow_left m _
  have w : tight n < (s*cost n+1)*price n := by
    rw [groups] at h
    exact (Nat.div_lt_iff_lt_mul (by unfold price;omega)).mp (Nat.lt_succ_of_le h)
  have l := ForestDualRows.margin a
  have g : 2^bits n ≤ tight n * 2^(6*c) := by
    apply le_trans _ (Nat.mul_le_mul_right _ (rows a))
    rw [← pow_add,remaining,Nat.sub_add_cancel (by omega : 6*clock ((n+2)^6)≤bits n)]
  have z : s*cost n+1≤(s+1)*2^(c*(5*(n+1))) := by
    rw [add_mul,one_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ v) (Nat.two_pow_pos _)
  apply lt_of_le_of_lt g
  apply lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right w (Nat.two_pow_pos _))
  apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul z u)).trans
  unfold fee c
  rw [pow_add (2:ℕ) (6*_+_),pow_add (2:ℕ) (6*_)]
  exact le_of_eq (by ring)
theorem forced (bad : ∃ x,0<x ∧ ¬Converges x) :
    ∃ᶠ n in atTop, ∃ (S : Finset ℕ) (D : ℕ → Data n), Matrix S D ∧
      2^bits n < (S.card+1)*2^fee n := by
  apply ((ForestDualTriple.forced bad).and_eventually (eventually_ge_atTop (2^128))).mono
  rintro n ⟨g,a⟩
  obtain ⟨S,D,h,l⟩ := extract g
  exact ⟨S,D,h,budget a l⟩
#print axioms extract
#print axioms forced
end
end GuardDualSync
