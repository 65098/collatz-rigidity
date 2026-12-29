-- Lean 4.30.0-rc2. Cost of all short cross-row exclusions, no convergence assumptions.
import SourceBranch
namespace GuardPackRight
open Finset Classical CrossScale
noncomputable section
theorem thin {α : Type} (S : Finset ℕ) (A : Finset α) (f : α → ℕ → ℕ)
    (p : ∀ a∈A, Set.InjOn (f a) S) :
    ∃ U⊆S, S.card ≤ U.card*(1+A.card*A.card) ∧
    ∀ i∈U, ∀ k∈U, i≠k → ∀ a∈A, ∀ b∈A, f a i≠f b k := by
  let B := fun i => insert i ((A ×ˢ A).biUnion fun q => S.filter fun k => f q.1 i=f q.2 k)
  have cap (i) : (B i).card≤1+A.card*A.card := by
    apply (card_insert_le ..).trans
    rw [add_comm 1]
    apply Nat.add_le_add_right
    apply card_biUnion_le.trans
    rw [← card_product,← mul_one (A ×ˢ A).card,← smul_eq_mul]
    apply sum_le_card_nsmul
    intro q v
    apply card_le_one.mpr
    intro j a k b
    obtain ⟨u,e⟩ := mem_filter.mp a
    obtain ⟨t,g⟩ := mem_filter.mp b
    exact p q.2 (mem_product.mp v).2 u t (e.symm.trans g)
  let ok := fun (U : Finset ℕ) => ∀ i∈U, ∀ k∈U, i≠k → ∀ a∈A, ∀ b∈A, f a i≠f b k
  let D := S.powerset.filter ok
  have z : ∅∈D := by simp [D,ok]
  obtain ⟨U,m,h⟩ := exists_max_image D Finset.card ⟨_,z⟩
  obtain ⟨u,w⟩ := mem_filter.mp m
  have t := mem_powerset.mp u
  refine ⟨U,t,?_,w⟩
  have sub : S⊆U.biUnion B := by
    intro k v
    by_contra r
    have e : k∉U := fun a => r (mem_biUnion.mpr ⟨k,a,mem_insert_self ..⟩)
    have b (i) (a : i∈U) (x) (l : x∈A) (y) (g : y∈A) (q : f x i=f y k) : False :=
      r (mem_biUnion.mpr ⟨i,a,mem_insert_of_mem (mem_biUnion.mpr
        ⟨(x,y),mem_product.mpr ⟨l,g⟩,mem_filter.mpr ⟨v,q⟩⟩)⟩)
    have y : insert k U∈D := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset v t),?_⟩
      intro i a j c n x l y g q
      rcases mem_insert.mp a with rfl|a1 <;> rcases mem_insert.mp c with rfl|c1
      · exact n rfl
      · exact b _ c1 y g x l q.symm
      · exact b _ a1 x l y g q
      exact w _ a1 _ c1 n x l y g q
    have l := h _ y
    rw [card_insert_of_notMem e] at l
    omega
  rw [← smul_eq_mul]
  exact (card_le_card sub).trans (card_biUnion_le.trans (sum_le_card_nsmul _ _ _ (fun i _ => cap i)))
theorem short {x y t w : ℕ} (l : t≤w) (e : x%2^w=y%2^w) (v : run x t=run y t) : x=y := by
  have b (x : ℕ) := (SourceBranch.shadow l (x%2^w) (x/2^w)).2
  have a := b x
  have c := b y
  rw [Nat.mod_add_div] at a c
  rw [a,c,e] at v
  unfold SourceBranch.arm at v
  have g := Nat.eq_of_mul_eq_mul_left (by positivity : 0<2^(w-t))
    (Nat.eq_of_mul_eq_mul_left (by positivity : 0<3^Clock24.odds (y%2^w) t) (Nat.add_left_cancel v))
  exact (Nat.mod_add_div x (2^w)).symm.trans (by rw [e,g,Nat.mod_add_div])
theorem protect (S I : Finset ℕ) (w : ℕ) (x O : ℕ → ℕ) (u : Set.InjOn x S)
    (h : ∀ i∈S, ∀ k∈S, x i%2^w=x k%2^w) :
    ∃ U⊆S, S.card ≤ U.card*(1+(I.card*((w+1)*2))*(I.card*((w+1)*2))) ∧
      ∀ i∈U, ∀ k∈U, i≠k → ∀ j∈I, ∀ b∈I, ∀ t≤w, ∀ v≤w, ∀ a<2, ∀ c<2,
        run (x i+O j+a) t≠run (x k+O b+c) v := by
  let A := I ×ˢ (range (w+1) ×ˢ range 2)
  let f := fun (q : ℕ × ℕ × ℕ) i => run (x i+O q.1+q.2.2) q.2.1
  have p (q) (m : q∈A) : Set.InjOn (f q) S := by
    intro i a k b e
    have r : (x i+O q.1+q.2.2)%2^w=(x k+O q.1+q.2.2)%2^w := by
      rw [Nat.add_mod,Nat.add_mod (x k+_),Nat.add_mod (x i),Nat.add_mod (x k),h i a k b]
    have l := mem_range.mp (mem_product.mp (mem_product.mp m).2).1
    exact u a b (Nat.add_right_cancel (Nat.add_right_cancel (short (Nat.le_of_lt_succ l) r e)))
  obtain ⟨U,r,l,g⟩ := thin S A f p
  simp only [A,card_product,card_range] at l
  refine ⟨U,r,l,?_⟩
  intro i a k b e j s d m t v z w0 l n c o
  exact g i a k b e (j,t,l) (mem_product.mpr ⟨s,mem_product.mpr
    ⟨mem_range.mpr (Nat.lt_succ_of_le v),mem_range.mpr n⟩⟩) (d,z,c) (mem_product.mpr ⟨m,mem_product.mpr
    ⟨mem_range.mpr (Nat.lt_succ_of_le w0),mem_range.mpr o⟩⟩)
#print axioms protect
end
end GuardPackRight
