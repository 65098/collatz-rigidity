-- Lean 4.30.0-rc2. Identical clock vectors, identical low bits, distinct sources.
import GuardPackShape
import ForestGateFiber
namespace GuardPackClock
open GuardPackShape ForestGateFamily Filter Finset Classical GateTest FloorVisits
open CrossScale Clock24 IslandPortPostFork
noncomputable section
def bits (n : ℕ) := base n/250
def cap (n : ℕ) := 6*(n+2)^6+1
abbrev Color (n : ℕ) (I : Finset ℕ) :=
  Fin (2^bits n) × (I → Fin (cap n) × Fin (cap n))
theorem price {n : ℕ} (a : 5000≤n) {I : Finset ℕ} (h : I.card=n+1) :
    Fintype.card (Color n I)*2^bits n ≤ 2^extra n := by
  have b : cap n≤2^(6*(n+2)+3) := by
    rw [pow_add,pow_mul',show (2:ℕ)^3=8 by decide]
    have v := Nat.pow_le_pow_left (Nat.lt_two_pow_self : n+2<2^(n+2)).le 6
    unfold cap
    have z : 0<(2^(n+2):ℕ)^6 := by positivity
    omega
  have f : 500*((6*(n+2)+3+(6*(n+2)+3))*(n+1)+1)≤base n := by
    unfold base
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le a
    ring_nf
    omega
  simp only [Color,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,h]
  apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (Nat.mul_le_mul b b) (n+1)))).trans
  rw [← pow_add,← pow_mul,← pow_add,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  unfold bits base extra at *
  omega
theorem pick {n : ℕ} (a : 5000≤n) {I S : Finset ℕ} (h : I.card=n+1)
    (k : 2^extra n<S.card) (F : ℕ → Color n I) :
    ∃ U⊆S, 2^bits n<U.card ∧ ∀ i∈U, ∀ l∈U,F i=F l := by
  let G := fun z => S.filter fun i => F i=z
  suffices ∃ z,2^bits n<(G z).card by
    obtain ⟨z,t⟩ := this
    exact ⟨_,filter_subset ..,t,fun _ v _ w => (mem_filter.mp v).2.trans (mem_filter.mp w).2.symm⟩
  by_contra! r
  have u : S ⊆ univ.biUnion G :=
    fun i v => mem_biUnion.mpr ⟨_,mem_univ _,mem_filter.mpr ⟨v,rfl⟩⟩
  apply k.not_ge
  apply le_trans _ (GuardPackClock.price a h)
  rw [← card_univ,← smul_eq_mul]
  exact (card_le_card u).trans (card_biUnion_le.trans (sum_le_card_nsmul _ _ _ (fun z _ => r z)))
def synced (n : ℕ) :=
  ∃ (I S : Finset ℕ) (b : ℕ) (x : ℕ → ℕ) (f : ℕ → Finset ℕ) (m o : ℕ → ℕ),
    I.card=n+1 ∧ (∀ j∈I,base n+1≤j ∧ j≤(n+2)^6) ∧ 2^bits n<S.card ∧
    (∀ i∈S,x i<2^start n ∧ row n b I (x i) (f i)) ∧
    (∀ i∈S, ∀ k∈S, i≠k →
      Disjoint ((f i).biUnion (trace (extra n+1))) ((f k).biUnion (trace (extra n+1)))) ∧
    Set.InjOn x S ∧ (∀ i∈S, ∀ k∈S,x i%2^bits n=x k%2^bits n) ∧
    ∀ i∈S, ∀ j∈I, ∃ z∈f i, Landing (2^height n) (x i+offset n b j) z (m j) ∧
      odds (x i+offset n b j) (m j)=o j
theorem extract {n : ℕ} (a : 5000≤n) (g : grid n) : synced n := by
  obtain ⟨I,S,b,x,f,h,l,k,r,d⟩ := g
  have A (i) (u : i∈S) := (r i u).2
  unfold row at A
  dsimp only at A
  choose! m z H using A
  let o := fun i j => odds (x i+offset n b j) (m i j)
  have cap0 : 0<cap n := Nat.succ_pos _
  let F : ℕ → Color n I := fun i => (⟨_,Nat.mod_lt (x i) (Nat.two_pow_pos (bits n))⟩,
    fun j => (⟨_,Nat.mod_lt (m i j) cap0⟩,⟨_,Nat.mod_lt (o i j) cap0⟩))
  obtain ⟨U,s,t,E⟩ := pick a h k F
  obtain ⟨p,q⟩ := card_pos.mp ((Nat.zero_le _).trans_lt t)
  refine ⟨I,U,b,x,f,m p,o p,h,l,t,fun i v => r i (s v),
    fun i v j w => d i (s v) j (s w),?_,fun i v j w =>
      congrArg (fun c : Color n I => c.1.val) (E i v j w),?_⟩
  · intro i v j w e
    by_contra ne
    obtain ⟨y,Y⟩ := card_pos.mp (by omega : 0<I.card)
    have M (i) (v : i∈U) : z i y∈(f i).biUnion (trace (extra n+1)) := by
      rw [(H i (s v)).1]
      exact mem_biUnion.mpr ⟨_,mem_image_of_mem _ Y,
        mem_image.mpr ⟨0,mem_range.mpr (Nat.succ_pos _),rfl⟩⟩
    have L := ((H i (s v)).2.1 y Y).2.1
    rw [e] at L
    have eq := ForestGateFiber.unique L ((H j (s w)).2.1 y Y).2.1
    exact disjoint_left.mp (d i (s v) j (s w) ne) (M i v) (eq.symm ▸ M j w)
  intro i v j w
  have R (i) (u : i∈U) : ((F i).2 ⟨j,w⟩).1.val=m i j ∧ ((F i).2 ⟨j,w⟩).2.val=o i j := by
    have B : m i j<cap n := by
      have := ((H i (s u)).2.1 j w).2.2.2
      have := (l j w).2
      unfold cap;omega
    exact ⟨Nat.mod_eq_of_lt B,Nat.mod_eq_of_lt ((ForestGateFiber.oddCount _ _).trans_lt B)⟩
  have M := (R i v).1.symm.trans ((congrArg (fun c : Color n I => (c.2 ⟨j,w⟩).1.val)
    (E i v p q)).trans (R p q).1)
  have O := (R i v).2.symm.trans ((congrArg (fun c : Color n I => (c.2 ⟨j,w⟩).2.val)
    (E i v p q)).trans (R p q).2)
  rw [← M,(H i (s v)).1]
  exact ⟨_,mem_image_of_mem _ w,((H i (s v)).2.1 j w).2.1,O⟩
theorem forced (bad : ∃ x, 0<x ∧ ¬Converges x) : ∃ᶠ n in atTop, synced n := by
  exact ((GuardPackShape.forced bad).and_eventually (eventually_ge_atTop 5000)).mono
    (fun _ h => extract h.2 h.1)
#print axioms forced
end
end GuardPackClock
