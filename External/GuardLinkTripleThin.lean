-- Lean 4.30.0-rc2. Two independent relative displacements, six consistent orientations.
import GuardLinkSix
namespace GuardLinkTripleThin
open GuardLinkSix Finset Classical
noncomputable section
theorem slab {S : Finset ℕ} {f : ℕ → ℤ} {b d r : ℕ}
    (a : ∀ x∈S, |f x|<(2:ℤ)^b) (l : d≤b) (h : 2^(d+1)*r<S.card) :
    ∃ W⊆S,r<W.card ∧
      ∀ x∈W,∀ y∈W, (2:ℤ)^d*|f x-f y| < 2^b := by
  let M := (2:ℤ)^(b-d)
  let t := fun x => ((f x+2^b)/M).toNat
  have H : 0<M := by unfold M;positivity
  have E : (2:ℤ)^d*M=2^b := by unfold M;rw [←pow_add,Nat.add_sub_of_le l]
  have pos (x) (p : x∈S) : 0≤f x+2^b := by have := abs_lt.mp (a x p);omega
  have J (x) (p : x∈S) : (t x:ℤ)=(f x+2^b)/M :=
    Int.toNat_of_nonneg (Int.ediv_nonneg (pos x p) H.le)
  have B (x) (p : x∈S) : t x∈range (2^(d+1)) := by
    apply mem_range.mpr
    zify
    rw [J x p,Int.ediv_lt_iff_lt_mul H,pow_succ,mul_right_comm,E]
    have := abs_lt.mp (a x p)
    omega
  have ex : ∃ i∈range (2^(d+1)),r<(S.filter fun x => t x=i).card := by
    by_contra! m
    apply h.not_ge
    calc
      _ ≤ ((range (2^(d+1))).biUnion fun i => S.filter fun x => t x=i).card :=
        card_le_card (fun x q => mem_biUnion.mpr ⟨_,B x q,mem_filter.mpr ⟨q,rfl⟩⟩)
      _ ≤ _ := card_biUnion_le.trans ((sum_le_sum m).trans (by simp))
  obtain ⟨i,_,u⟩ := ex
  refine ⟨_,filter_subset ..,u,?_⟩
  intro x p y q
  obtain ⟨P,v⟩ := mem_filter.mp p
  obtain ⟨Q,o⟩ := mem_filter.mp q
  have D : (f x+2^b)/M=(f y+2^b)/M := by rw [←J x P,←J y Q,v,o]
  have U := Int.emod_add_mul_ediv (f x+2^b) M
  rw [D] at U
  have := Int.emod_add_mul_ediv (f y+2^b) M
  have := Int.emod_lt_of_pos (f x+2^b) H
  have := Int.emod_lt_of_pos (f y+2^b) H
  have := Int.emod_nonneg (f x+2^b) H.ne'
  have := Int.emod_nonneg (f y+2^b) H.ne'
  exact (mul_lt_mul_of_pos_left (show |f x-f y|<M by rw [abs_lt];omega)
    (show (0:ℤ)<2^d by positivity)).trans_eq E
theorem three {S E : Finset ℕ} (p : E.card=3) (f : ℕ → ℕ → ℤ) {b d r : ℕ}
    (a : ∀ x∈E,∀ y∈E,∀ i∈S,|f x i-f y i|<(2:ℤ)^b)
    (l : d+1≤b) (h : 2^(2*(d+2))*r^6<S.card) :
    ∃ W⊆S, r<W.card ∧ ∃ x y z, E={x,y,z} ∧ x≠y ∧ x≠z ∧ y≠z ∧
      ∀ i∈W,∀ j∈W,i<j → sorted f x y z i j ∧
        (2:ℤ)^d*((f z j-f z i)-(f x j-f x i))<2^b := by
  obtain ⟨x,y,z,X,Y,Z,G⟩ := card_eq_three.mp p
  have x0 : x∈E := by simp [G]
  have y0 : y∈E := by simp [G]
  have z0 : z∈E := by simp [G]
  rw [two_mul,pow_add,mul_assoc] at h
  obtain ⟨U,u,w,H⟩ := slab (f:=fun i => f x i-f y i) (a x x0 y y0) l h
  obtain ⟨V,v,q,K⟩ := slab (S:=U) (f:=fun i => f z i-f y i) (fun i t => a z z0 y y0 i (u t)) l w
  obtain ⟨t,W,s,e,o⟩ := triple f x y z q
  let T := GuardLinkSix.order x y z t
  have B : E={T.1,T.2.1,T.2.2} ∧ T.1≠T.2.1 ∧ T.1≠T.2.2 ∧ T.2.1≠T.2.2 := by
    rw [G]
    have Q : E={T.1,T.2.1,T.2.2} := by
      rw [G];ext
      fin_cases t <;> simp [T,GuardLinkSix.order] <;> tauto
    rw [←G]
    refine ⟨Q,?_⟩
    fin_cases t <;> simp [T,GuardLinkSix.order,X,Y,Z,Ne.symm X,Ne.symm Y,Ne.symm Z]
  refine ⟨W,s.trans (v.trans u),e,T.1,T.2.1,T.2.2,B.1,B.2.1,B.2.2.1,B.2.2.2,?_⟩
  intro i M j N r0
  refine ⟨o i M j N r0,?_⟩
  have h1 := H j (v (s N)) i (v (s M))
  have h2 := K j (s N) i (s M)
  rw [pow_succ] at h1 h2
  have D (c) (t : c∈E) :
      (2:ℤ)^(d+1)*|(f c j-f c i)-(f y j-f y i)|<2^b := by
    rw [G] at t
    simp only [mem_insert,mem_singleton] at t
    rcases t with rfl|rfl|rfl
    · rw [show f c j-f c i-(f y j-f y i)=f c j-f y j-(f c i-f y i) by ring,pow_succ];exact h1
    · simp
    rw [show f c j-f c i-(f y j-f y i)=f c j-f y j-(f c i-f y i) by ring,pow_succ];exact h2
  have A := D T.1 (by rw [B.1];simp)
  have C := D T.2.2 (by rw [B.1];simp)
  rw [pow_succ,←abs_of_nonneg (show (0:ℤ)≤2^d*2 by positivity),←abs_mul,abs_lt] at A C
  linarith only [A.1,C.2]
#print axioms three
end
end GuardLinkTripleThin
