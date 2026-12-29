-- Lean 4.30.0-rc2, External/ForestGatePacking.
import ForestGatePacking
namespace GuardPackShape
open ForestGatePacking ForestGateFamily Filter Finset Classical FloorVisits GateTest
open CrossScale IslandPortDigitGate IslandPortPostFork
noncomputable section
def base (n : ℕ) := (n+1)^6
def width (n : ℕ) := (n+2)^6-base n
def start (n : ℕ) := base n-extra n
def top (n y : ℕ) := prefixAt y ((n+2)^6)/2^start n
def shapes (n : ℕ) :=
  (Icc (base n+1) ((n+2)^6)).powerset ×ˢ range (2^(width n+extra n+1))
theorem price {n : ℕ} (a : 5000≤n) :
    (shapes n).card * 2^extra n < copies n := by
  have l : 500 * (n+2)^6 + 501 ≤ 501*(n+1)^6 := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le a
    ring_nf
    gcongr <;> norm_num
  rw [shapes,card_product,card_powerset,Nat.card_Icc,card_range,← pow_add,← pow_add,copies]
  apply Nat.pow_lt_pow_right (by decide)
  unfold width extra base
  have h := Nat.pow_le_pow_left (show n+1≤n+2 by omega) 6
  omega
theorem fits {n : ℕ} (y : ℕ) {I : Finset ℕ}
    (v : ∀ j∈I,base n+1≤j ∧ j≤(n+2)^6) : (I,top n y)∈shapes n := by
  refine mem_product.mpr ⟨mem_powerset.mpr (fun j h => mem_Icc.mpr (v j h)),mem_range.mpr ?_⟩
  rw [top,Nat.div_lt_iff_lt_mul (by positivity),← pow_add]
  exact (Nat.mod_lt _ (Nat.two_pow_pos _)).trans_le
    (Nat.pow_le_pow_right (by decide) (by unfold width start;omega))
theorem select {n : ℕ} (a : 5000≤n) (f : ℕ → Finset ℕ × ℕ)
    (m : ∀ i<copies n,f i∈shapes n) :
    ∃ I b S, S⊆range (copies n) ∧ 2^extra n<S.card ∧ ∀ i∈S,f i=(I,b) := by
  let F := fun z => (range (copies n)).filter fun i => f i=z
  suffices ∃ z∈shapes n,2^extra n<(F z).card by
    obtain ⟨⟨I,b⟩,_,t⟩ := this
    exact ⟨I,b,_,filter_subset ..,t,fun _ v => (mem_filter.mp v).2⟩
  by_contra! r
  have u : range (copies n) ⊆ (shapes n).biUnion F :=
    fun i v => mem_biUnion.mpr ⟨_,m i (mem_range.mp v),mem_filter.mpr ⟨v,rfl⟩⟩
  apply (price a).not_ge
  rw [← card_range (copies n),← smul_eq_mul]
  exact (card_le_card u).trans (card_biUnion_le.trans (sum_le_card_nsmul _ _ _ r))
def offset (n b j : ℕ) := 2^start n*(b%2^(j+1-start n))
theorem translate {n b j y : ℕ} (e : top n y=b) (l : base n+1≤j) (u : j≤(n+2)^6) :
    prefixAt y j = y%2^start n + offset n b j := by
  let v := prefixAt y ((n+2)^6)
  have p : start n≤j+1 := by unfold start;omega
  have g : v%2^start n=y%2^start n :=
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ (by omega))
  have h : v%2^(j+1)=prefixAt y j := Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ (by omega))
  rw [← h,← g,offset,← e,show 2^(j+1)=2^start n*2^(j+1-start n) by rw [← pow_add,Nat.add_sub_of_le p],Nat.mod_mul]
  rfl
def row (n b : ℕ) (I : Finset ℕ) (x : ℕ) (T : Finset ℕ) :=
  let p := fun j => x+offset n b j
  ∃ m z : ℕ → ℕ, T=I.image z ∧
    (∀ j∈I, p j∈pool j ∧ Landing (2^height n) (p j) (z j) (m j) ∧
      0<m j ∧ m j≤6*j) ∧
    (∀ j∈I, ∀ k∈I, ∀ i t, run (p j) i ≠ run (p k+1) t) ∧
    ∀ j∈I, ∀ k∈I, k<j → ∀ i≤m j+extra n, ∀ t≤m k+extra n,
      run (p j) i ≠ run (p k) t
def grid (n : ℕ) :=
  ∃ (I S : Finset ℕ) (b : ℕ) (x : ℕ → ℕ) (f : ℕ → Finset ℕ),
    I.card=n+1 ∧ (∀ j∈I,base n+1≤j ∧ j≤(n+2)^6) ∧ 2^extra n<S.card ∧
    (∀ i∈S,x i<2^start n ∧ row n b I (x i) (f i)) ∧
    ∀ i∈S, ∀ k∈S, i≠k →
      Disjoint ((f i).biUnion (trace (extra n+1))) ((f k).biUnion (trace (extra n+1)))
theorem extract {n : ℕ} (a : 5000≤n) (h : packed n) : grid n := by
  obtain ⟨f,g,d⟩ := h
  have t (i) (u : i<copies n) := (g i u).2.2
  unfold bundle at t
  choose! y J m z H using t
  have v (i) (u : i<copies n) (j) (w : j∈J i) : base n+1≤j ∧ j≤(n+2)^6 :=
    ⟨((H i u).2.2.1 j w).1,((H i u).2.2.1 j w).2.1⟩
  obtain ⟨I,b,S,r,k,E⟩ := select a (fun i => (J i,top n (y i))) (fun i u => fits _ (v i u))
  obtain ⟨o,q⟩ := card_pos.mp ((Nat.zero_le _).trans_lt k)
  have L := mem_range.mp (r q)
  have B : J o=I := congrArg Prod.fst (E o q)
  refine ⟨I,S,b,fun i => y i%2^start n,f,by rw [← B];exact (H o L).1,
    by rw [← B];exact v o L,k,?_,fun i u j w => d i (mem_range.mp (r u)) j (mem_range.mp (r w))⟩
  intro i u
  have e : J i=I := congrArg Prod.fst (E i u)
  have l := mem_range.mp (r u)
  have A (j) (w : j∈J i) := translate (show top n (y i)=b from congrArg Prod.snd (E i u))
    (v i l j w).1 (v i l j w).2
  rw [← e]
  obtain ⟨_,s,r1,r2,r3⟩ := H i l
  refine ⟨Nat.mod_lt _ (Nat.two_pow_pos _),m i,z i,s,?_,?_,?_⟩
  · intro j w
    dsimp only;rw [← A j w]
    exact (r1 j w).2.2
  · intro j w k p
    dsimp only;rw [← A j w,← A k p]
    exact r2 j w k p
  intro j w k p
  dsimp only;rw [← A j w,← A k p]
  exact r3 j w k p
theorem forced (bad : ∃ x, 0<x ∧ ¬Converges x) : ∃ᶠ n in atTop, grid n := by
  exact ((ForestGatePacking.forced bad).and_eventually (eventually_ge_atTop 5000)).mono
    (fun _ h => extract h.2 h.1)
#print axioms forced
end
end GuardPackShape
