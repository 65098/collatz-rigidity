-- Lean 4.30.0-rc2. External/DepthPacking. Select a common fully usable subgrid.
import DepthPacking
import IslandPortBitCost
namespace IslandPortSubgrid
open DepthPacking IslandPortMulti IslandRestart Classical
noncomputable section
variable {h L n : ℕ} {D : ℕ → ℕ} {T : Finset ℕ} {I J : ℕ → ℕ → ℕ}

theorem mask (p : Frame h L n D T I J) :
    ∃ S ⊆ T, ∃ A : Finset ℕ, A ⊆ Finset.range n ∧
      T.card≤2^n*S.card ∧ h≤128*L*A.card ∧
      ∀ x∈S, good I J L x n=A := by
  let f x := good I J L x n
  let U := T.image f
  have t : T.Nonempty := by
    by_contra w
    have := p.2.1
    rw [Finset.not_nonempty_iff_eq_empty.mp w] at this
    simp at this
  obtain ⟨A,u,w⟩ := Finset.exists_max_image U (fun a => (T.filter fun x => f x=a).card)
    (t.image f)
  obtain ⟨x,m,e⟩ := Finset.mem_image.mp u
  have a : U ⊆ (Finset.range n).powerset := by
    intro b z
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp z
    exact Finset.mem_powerset.mpr (Finset.filter_subset _ _)
  have z : U.card≤2^n := by simpa using Finset.card_le_card a
  refine ⟨T.filter fun x => f x=A,Finset.filter_subset _ _,A,Finset.mem_powerset.mp (a u),
    ?_,by rw [← e];exact p.2.2.2.2.2.2.2 x m,fun y v => (Finset.mem_filter.mp v).2⟩
  apply le_trans _ (Nat.mul_le_mul_right _ z)
  have r := Finset.sum_le_card_nsmul U (fun b => (T.filter fun y => f y=b).card)
    _ w
  rw [smul_eq_mul] at r
  apply le_trans _ r
  have v := Finset.sum_fiberwise_of_maps_to (s:=T) (g:=f) (t:=U)
    (fun x b => Finset.mem_image_of_mem f b) (fun _ => (1:ℕ))
  simpa using v.ge

def Grid (h L B : ℕ) (E : ℕ → ℕ) (S : Finset ℕ) (P Q : ℕ → ℕ → ℕ) :=
  S ⊆ DepthPool.pool h ∧ h≤128*L*B ∧
  (∀ d<B, E d ∈ DepthPool.band h) ∧
  (∀ d<B, ∀ e<B, d<e → E d+L≤E e) ∧
  (∀ x∈S, ∀ d<B, First (E d) x (P x d) ∧ First (E d) (x+1) (Q x d) ∧
    top P Q x d≤h ∧ L≤top P Q x d ∧ usable P Q L x d) ∧
  (∀ x∈S, ∀ d<B, ∀ e<B, d<e → top P Q x d + L ≤ top P Q x e)

theorem subgrid (p : Frame h L n D T I J) (l : 0<L) :
    ∃ B E S P Q, Grid h L B E S P Q ∧ S ⊆ T ∧ n≤128*B ∧ T.card≤2^n*S.card := by
  obtain ⟨S,u,A,r,m,a,f⟩ := mask p
  obtain ⟨sub,_,b,c,e,g,k,_⟩ := p
  let z (d : ℕ) := if h : d<A.card then A.orderEmbOfFin rfl ⟨d,h⟩ else 0
  have v (d) (q : d<A.card) : z d∈A := by
    unfold z;rw [dif_pos q];exact A.orderEmbOfFin_mem rfl _
  have w (d) (q : d<A.card) := Finset.mem_range.mp (r (v d q))
  have ord (d) (q : d<A.card) (i) (j : i<A.card) (t : d < i) : z d<z i := by
    unfold z;rw [dif_pos q,dif_pos j]
    exact (A.orderEmbOfFin rfl).strictMono (show (⟨d,q⟩ : Fin A.card)<⟨i,j⟩ from t)
  refine ⟨A.card,fun d => D (z d),S,fun x d => I x (z d),fun x d => J x (z d),
    ⟨u.trans sub,a,fun d q => c _ (w d q),fun d q i j t => e _ (w d q) _ (w i j) (ord d q i j t),
      ?_,fun x t d q i j y => k x (u t) _ (w d q) _ (w i j) (ord d q i j y)⟩,u,?_,m⟩
  · intro x t d q
    obtain ⟨M,N,R,V⟩ := g x (u t) _ (w d q)
    have F : z d ∈ good I J L x n := by rw [f x t];exact v d q
    exact ⟨M,N,R,V,(Finset.mem_filter.mp F).2⟩
  apply Nat.le_of_mul_le_mul_right _ l
  rw [mul_right_comm 128];exact b.trans a
#print axioms subgrid
end
end IslandPortSubgrid
