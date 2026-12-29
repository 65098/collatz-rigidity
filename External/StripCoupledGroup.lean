-- Lean 4.30.0-rc2. Independent finite control on original adjacent sources.
import StripCoupledDual
namespace StripCoupledGroup
open Clock24 CrossScale GateTest FloorVisits Finset Classical StripPrice GuardClockTail
noncomputable section
variable {j x y u v a b t m n i : ℕ}

open StripCoupledWide StripCoupledGuard StripCoupledDual
variable {V : Finset ℕ}
def Common (j h : ℕ) (V : Finset ℕ) :=
  ∀ a≤1,∃ t≤40000*j,∃ z d,∀ i∈V, Landing (2^h) (X j i+a) z t ∧ odds (X j i+a) t=d

def Avoid (j : ℕ) (V : Finset ℕ) :=
  ∀ i∈V,∀ k∈V,∀ m≤40000*j,∀ n≤40000*j,run (X j i) m≠run (X j k+1) n

def Late (j : ℕ) (V : Finset ℕ) :=
  ∀ i∈V,∀ a≤1,∀ m≤40000*j,run (X j i+a) m≤2^(31720*j) → 996*(40000*j)<1000*m

theorem late (p : 2^48≤j) (s : V⊆pool j) : Late j V := by
  intro i I a l m r h
  let x := X j i+a
  have g := band p (s I) l
  have o := g.2.2 m r
  have v : 2^(84*(odds x m/53))≤3^odds x m := by
    rw [pow_mul]
    apply (Nat.pow_le_pow_left (by decide : 2^84≤3^53) _).trans
    rw [←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have c : 2^(84*(odds x m/53))*2^(40000*j)≤2^m*2^(31720*j) :=
    (Nat.mul_le_mul v g.1).trans ((OddCharge.ordered x m).trans (Nat.mul_le_mul_left _ h))
  rw [←pow_add,←pow_add] at c
  have := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp c
  unfold x at *;omega

theorem pick {α : Type} [Fintype α] (F : ℕ → α)
    (h : Fintype.card α*n<V.card) :
    ∃ S⊆V,n<S.card ∧ ∀ i∈S,∀ v∈S,F i=F v := by
  let W := fun z => V.filter (fun i => F i=z)
  suffices ∃ z,n<(W z).card by
    obtain ⟨z,v⟩ := this
    exact ⟨_,filter_subset ..,v,fun _ I _ J => (mem_filter.mp I).2.trans (mem_filter.mp J).2.symm⟩
  by_contra! d
  have a : V⊆univ.biUnion W := fun i I => mem_biUnion.mpr ⟨_,mem_univ _,mem_filter.mpr ⟨I,rfl⟩⟩
  apply h.not_ge
  rw [←card_univ,←smul_eq_mul]
  exact (card_le_card a).trans (card_biUnion_le.trans (sum_le_card_nsmul _ _ _ (fun i _ => d i)))

theorem many (p : 2^48≤j) :
    ∃ V⊆pool j,2^(8268*j)<V.card ∧ Common j (31720*j) V ∧
      Avoid j V ∧ Late j V ∧ ∀ i∈V,∀ k∈V,i/2^(8276*j)=k/2^(8276*j) := by
  have A (a : ℕ) (l : a≤1) (i : ℕ) (I : i∈pool j) : ∃ m,stop j a i m := arrive p I l
  choose! M H using A
  let F := fun i => key j i (M 0 i) (M 1 i)
  have price : Fintype.card (Code j)*2^(8268*j)<(pool j).card := by
    rw [size,←pow_add]
    have r := Nat.pow_lt_pow_right (by decide : 1<2) (show 31726*j+8268*j+1<39996*j by omega)
    rw [pow_succ] at r
    have := large p
    omega
  obtain ⟨S,g,m,d⟩ := pick F price
  have B (i : ℕ) (I : i∈S) : (F i).1.val=i/2^(8276*j) := by
    apply Nat.mod_eq_of_lt
    apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
    rw [←pow_add,show 31720*j+8276*j=39996*j by omega]
    exact (StripInterval.normal (g I)).1
  have eq (i) (I : i∈S) (k) (K : k∈S) : i/2^(8276*j)=k/2^(8276*j) := by rw [←B i I,←B k K,d i I k K]
  refine ⟨S,g,m,?_,fun _ I _ K _ u _ v => apart p (g I) (g K) (eq _ I _ K) u v,late p g,eq⟩
  obtain ⟨k,K⟩ := card_pos.mp ((Nat.two_pow_pos _).trans m)
  intro a l
  refine ⟨M a k,(H a l k (g K)).1,run (X j k+a) (M a k),odds (X j k+a) (M a k),?_⟩
  intro i I
  have h := H a l i (g I)
  have c : slot j a i (M a i)=slot j a k (M a k) := by
    rcases show a=0 ∨ a=1 by omega with rfl|rfl
    · exact congrArg (fun v : Code j => v.2.1) (d i I k K)
    exact congrArg (fun v : Code j => v.2.2) (d i I k K)
  obtain ⟨r,y,z⟩ := decode p (eq i I k K) h (H a l k (g K)) c
  exact ⟨⟨by rw [r] at z; exact z,(H a l k (g K)).2.2.1,fun v u => h.2.2.2 v (u.trans_eq r.symm)⟩,by rw [r] at y; exact y⟩

#print axioms late
#print axioms many
end
end StripCoupledGroup
