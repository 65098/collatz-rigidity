-- Lean 4.30.0-rc2. A single list over all start times and starting values.
import IslandPortRatioReturn
namespace IslandPortRatioMenu
open IslandPortRatioReturn CrossScale Clock24 OddCharge Finset Classical
noncomputable section
theorem reduce (x L : ℕ) :
    odds x L=odds (x%2^L) L ∧ loss x L=loss (x%2^L) L := by
  let y := x%2^L
  let d := x/2^L
  have e : y+2^L*d=x := Nat.mod_add_div .. 
  obtain ⟨a,b⟩ := DeepFork.shadow y d L
  rw [e] at a b
  refine ⟨a,?_⟩
  have c := ForkCollision.lossEq x L
  have f := ForkCollision.lossEq y L
  unfold top at c f
  rw [a,b,mul_add] at c
  have p : 3^odds y L*x=3^odds y L*y+2^L*(3^odds y L*d) := by
    calc
      _ = 3^odds y L*(y+2^L*d) := by rw [e]
      _ = _ := by ring
  rw [p] at c
  change loss x L=loss y L
  omega
def labels (L : ℕ) := ((range (2^L)) ×ˢ (range (2^L))).image fun z =>
  (tag z.1 z.2 L,tag z.2 z.1 L)
theorem label (X Y L : ℕ) : (tag X Y L,tag Y X L)∈labels L := by
  refine mem_image.mpr ⟨(X%2^L,Y%2^L),mem_product.mpr
    ⟨mem_range.mpr (Nat.mod_lt _ (Nat.two_pow_pos _)),mem_range.mpr (Nat.mod_lt _ (Nat.two_pow_pos _))⟩,?_⟩
  simp only [tag,← (reduce X L).1,← (reduce Y L).1,← (reduce X L).2,← (reduce Y L).2]
def menu (k L : ℕ) := (range (2^k)).filter fun q =>
  ∃ u∈labels L, returnAt k q u.1 u.2
theorem card (k L : ℕ) : (menu k L).card ≤ 4^L := by
  have u : ∀ q∈menu k L, ∃ z∈labels L, returnAt k q z.1 z.2 :=
    fun _ e => (mem_filter.mp e).2
  choose! f g h using u
  apply le_trans _ (show (labels L).card≤4^L from card_image_le.trans_eq (by
    rw [card_product,card_range,← mul_pow];rfl))
  apply card_le_card_of_injOn f g
  intro i a j b e
  have p := h i a
  rw [e] at p
  exact rigid p (h j b) (mem_range.mp (mem_filter.mp a).1) (mem_range.mp (mem_filter.mp b).1)
open IslandPortRatioProduct
theorem hit {x y t L q k R : ℕ} (a : 0 < L) (c : run x t%2=1)
    (s : odds y t=odds x t+q) (l : q<2^k)
    (p : (2:ℤ)^(k+2) ∣ (U x y t:ℤ)-U y x t)
    (u : (2:ℤ)^R ∣ (U x y (t+L):ℤ)-U y x (t+L)) (w : k+2≤L+R) :
    q∈menu k L :=
  mem_filter.mpr ⟨mem_range.mpr l,_,label (run x t) (run y t) L,x,y,t,L,R,a,c,s,p,u,w,rfl,rfl⟩
#print axioms hit
#print axioms card
end
end IslandPortRatioMenu
