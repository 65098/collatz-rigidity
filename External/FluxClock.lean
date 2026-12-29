import FluxLoss
namespace FluxClock
open Finset Classical CrossScale Clock24 NearLanding NearSites NearColumns
open LandingFlux FluxTrim StoppedVariance FluxLoss FloorVisits
noncomputable section
variable {n k H b j i s z t R D : ℕ}

def slab (n k H b s z R j t : ℕ) :=
  (row n k H b j s z).filter fun x =>
    ¬ breach R x (20*k) ∧ t ≤ 19*k ∧ Landing (2^b) x z t ∧ odds x t = s

def span (s R : ℕ) := Icc (2*s-R) (2*s+R)
def price (n k H b s z R j t : ℕ) : ℝ :=
  ((slab n k H b s z R j t).card:ℝ)/2^(gap n b j)

theorem window (d : 42*k ≤ 100*n) (J : j ∈ shifts k)
    (a : (slab n k H b s z R j t).Nonempty) :
    3^s*2^(100*(n-j)-t) ≤ z ∧ z < 4*(3^s*2^(100*(n-j)-t)) := by
  obtain ⟨x,X⟩ := a
  obtain ⟨v,_,w,u,f⟩ := mem_filter.mp X
  have y := mem_range.mp J
  have g := bounds (by omega : t ≤ 100*(n-j)) (mem_filter.mp (mem_filter.mp v).1).1
  have r := (DeepFork.shadow (x%2^t) (x/2^t) t).1
  rw [Nat.mod_add_div] at r
  unfold scale NearColumns.step NearColumns.length at g
  rwa [←r,f,u.1] at g

theorem order (d : 42*k ≤ 100*n) (I : i ∈ shifts k) (J : j ∈ shifts k)
    (a : (slab n k H b s z R i t).Nonempty) (v : (slab n k H b s z R j t).Nonempty) :
    j ≤ i := by
  by_contra! y
  have r := (window d I a).1.trans_lt (window d J v).2
  have w := mem_range.mp J
  obtain ⟨x,X⟩ := v
  have p := (mem_filter.mp X).2.2.1
  have f := Nat.pow_le_pow_right (by decide : 0<2)
    (by omega : 100*(n-j)-t+2 ≤ 100*(n-i)-t)
  rw [pow_add] at f
  linarith only [r,Nat.mul_le_mul_left (3^s) f]

theorem line :
    ((row n k H b j s z).card:ℝ)/2^(gap n b j) ≤
    ((lost n k H b j s z R).card:ℝ)/2^(gap n b j) +
      ∑ t ∈ span s R, price n k H b s z R j t := by
  have sub : row n k H b j s z ⊆ lost n k H b j s z R ∪
      (span s R).biUnion (slab n k H b s z R j) := by
    intro x X
    by_cases g : breach R x (20*k)
    · exact mem_union_left _ (mem_filter.mpr ⟨X,g⟩)
    obtain ⟨_,_,_,_,t,T,A,E⟩ := mem_filter.mp X
    have v : CentralSupport.delta t (odds x t) < R :=
      lt_of_not_ge fun v => g ⟨_,by omega,v⟩
    unfold CentralSupport.delta at v
    exact mem_union_right _ (mem_biUnion.mpr ⟨t,mem_Icc.mpr (by omega),mem_filter.mpr ⟨X,g,T,A,E⟩⟩)
  have h := ((card_le_card sub).trans (card_union_le ..)).trans
    (Nat.add_le_add_left card_biUnion_le _)
  unfold price
  rw [←sum_div,←add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast h

def block (n k H b s z R : ℕ) (p : ℕ × ℕ) := price n k H b s z R p.1 p.2
def active (n k H b s z R : ℕ) := (shifts k ×ˢ span s R).filter fun p =>
  (slab n k H b s z R p.1 p.2).Nonempty

theorem size (d : 42*k ≤ 100*n) : (active n k H b s z R).card ≤ 2*R+1 := by
  apply le_trans _ (show (span s R).card ≤ 2*R+1 by unfold span;rw [Nat.card_Icc];omega)
  apply card_le_card_of_injOn Prod.snd
  · exact fun _ X => (mem_product.mp (mem_filter.mp X).1).2
  rintro ⟨i,t⟩ X ⟨j,u⟩ Y e
  change t=u at e
  subst u
  obtain ⟨r,a⟩ := mem_filter.mp X
  obtain ⟨l,v⟩ := mem_filter.mp Y
  have I := (mem_product.mp r).1
  have J := (mem_product.mp l).1
  exact Prod.ext (le_antisymm (order d J I v a) (order d I J a v)) rfl

theorem cover : flux n k H b s z ≤ leak n k H b R s z +
    ∑ p ∈ active n k H b s z R, block n k H b s z R p := by
  apply (sum_le_sum (s:=shifts k) fun j _ =>
    line (n:=n) (k:=k) (H:=H) (b:=b) (s:=s) (z:=z) (j:=j) (R:=R)).trans
  rw [sum_add_distrib]
  apply le_of_eq
  unfold leak
  congr 1
  trans ∑ p ∈ shifts k ×ˢ span s R, block n k H b s z R p
  · rw [sum_product];rfl
  symm
  apply sum_subset (filter_subset ..)
  intro p P a
  have q : ¬(slab n k H b s z R p.1 p.2).Nonempty := fun v => a (mem_filter.mpr ⟨P,v⟩)
  simp [block,price,not_nonempty_iff_eq_empty.mp q]
#print axioms cover
end
end FluxClock
