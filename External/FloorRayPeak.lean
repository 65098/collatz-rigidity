import FloorPrefixPeak
import FloorRaySpeed
import FloorSlowExit
import FloorGoodDensity

/-! The odd orbit segment between successive exits spends time in a
single shell of permanent minima even when the points overshoot that shell. -/
namespace FloorRayPeak
open Finset EventualFloorFlow FloorRayTest FloorCanonical FloorAtomTail Q1Retention
open UnitUniform StreamEdge FloorGoodDensity
variable {N a b x j i X : ℕ}

theorem slow (p : exit N a) (q : exit (2*N) b) (u : a%3≠0)
    (h : least a=least x) (e : S^[j] a=b) (r : scaled x (2*N) ≤ 2*eta) :
    depth b < j := by
  apply FloorRaySpeed.long (location p).2.2.1 u h e q p.1
  push_cast
  linarith only [mul_le_mul_of_nonneg_left r (Nat.cast_nonneg (α:=ℝ) N)]

theorem segment (p : exit N a) (q : exit (2*N) b)
    (h : least a=least x) (e : S^[j] a=b) (l : i ∈ Icc 1 j) :
    S^[i] a%2=1 ∧ S^[i] a%3≠0 ∧ least (S^[i] a)=least x ∧
    minimum (S^[i] a) ∈ Ico N (2*N) := by
  obtain ⟨v,w⟩ := mem_Icc.mp l
  have g := FloorSlowExit.follow p (i-1)
  rw [← Function.iterate_succ_apply, show (i-1).succ=i by omega] at g
  refine ⟨g.1,g.2.1,(FloorRaySpeed.same (j:=i) (location p).2.2.1 rfl).trans h,
    mem_Ico.mpr ⟨p.2.trans g.2.2,?_⟩⟩
  obtain ⟨d,_,r⟩ := reach (S^[i] a) (by have := g.1;omega) (j-i)
  rw [←Function.iterate_add_apply,Nat.sub_add_cancel w,e] at r
  exact ((min_le _ d).trans_eq r).trans_lt q.1

theorem count (g : Set.InjOn (fun i => S^[i] a) ↑(range (j+1))) :
    ((Icc 1 j).image (fun i => S^[i] a)).card = j := by
  rw [card_image_of_injOn (g.mono (fun i hi =>
    mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hi).2))), Nat.card_Icc]
  omega

theorem height : ∃ C : ℕ, 0<C ∧ ∀ {N a b x j X : ℕ}, exit N a → exit (2*N) b →
    least a=least x → S^[j] a=b → Set.InjOn (fun i => S^[i] a) ↑(range (j+1)) →
    (∀ i ∈ Icc 1 j, S^[i] a ≤ X) →
    (N:ℝ)*j ≤ (C:ℝ)*X*FloorGoodDensity.shell x N := by
  obtain ⟨C,c,v⟩ := FloorPrefixPeak.bound
  refine ⟨C,c,?_⟩
  intro N a b x j X p q h e g m
  rw [←count g]
  apply v
  intro z hz
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
  obtain ⟨o,u,s,d⟩ := segment p q h e hi
  exact ⟨o,u,m i hi,d,s⟩

theorem bound : ∃ C : ℕ, 0<C ∧ ∀ {N a b x j X : ℕ}, exit N a → exit (2*N) b →
    a%3≠0 → least a=least x → S^[j] a=b →
    Set.InjOn (fun i => S^[i] a) ↑(range (j+1)) → (∀ i ∈ Icc 1 j, S^[i] a ≤ X) →
    scaled x (2*N) ≤ 2*eta →
    depth b < j ∧ (N:ℝ)*j ≤ (C:ℝ)*X*FloorGoodDensity.shell x N := by
  obtain ⟨C,c,w⟩ := height
  refine ⟨C,c,?_⟩
  intro N a b x j X p q u h e g m d
  exact ⟨slow p q u h e d,w p q h e g m⟩

#print axioms segment
#print axioms height
#print axioms bound
end FloorRayPeak
