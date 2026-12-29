-- Lean 4.30.0-rc2. Several early or late orbit segments, including an entire block of digit cousins.
import StripAnchor
namespace StripMultiAnchor
open StripAnchor CrossScale Clock24 GuardSourceTower Classical
noncomputable section

abbrev Plans := ℕ → ℕ → ℕ → ℕ → ℕ
def windows (Z L : Plans) : Table := fun B W r =>
  ((Finset.range (2^(W/96))) ×ˢ (Finset.range (2^(W/96)))).image
    (fun u => run (Z B W r u.1) (L B W r u.1+u.2))

theorem fits (Z L : Plans) : Fits (windows Z L) := by
  intro B W r
  unfold windows
  apply Finset.card_image_le.trans
  rw [Finset.card_product,Finset.card_range,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem paid (Z L : Plans) : Summable (mass (loss (windows Z L))) :=
  StripAnchor.paid (fits Z L)

theorem delay (Z L : Plans) {j k y m t a : ℕ} (u : y<2^(j+1)) (h : k≤j)
    (l : 96≤j-k) (b : j≤(j-k)^8) (v : y∉loss (windows Z L) j)
    (g : m≤j+1+(j-k)) (o : a<2^((j-k)/96))
    (d : L (k+1) (j-k) (y%2^(k+1)) a ≤ t+(j+1+(j-k)-m))
    (e : t+(j+1+(j-k)-m) < L (k+1) (j-k) (y%2^(k+1)) a + 2^((j-k)/96)) :
    run y m≠run (Z (k+1) (j-k) (y%2^(k+1)) a) t := by
  intro p
  apply StripAnchor.avoids u h l b v
  let s := L (k+1) (j-k) (y%2^(k+1)) a
  let n := t+(j+1+(j-k)-m)-s
  have q : n<2^((j-k)/96) := by unfold n s;omega
  apply Finset.mem_image.mpr
  refine ⟨(a,n),Finset.mem_product.mpr ⟨Finset.mem_range.mpr o,Finset.mem_range.mpr q⟩,?_⟩
  dsimp only
  rw [show L (k+1) (j-k) (y%2^(k+1)) a+n=t+(j+1+(j-k)-m) from Nat.add_sub_of_le d,
    shifted,← p,← shifted,Nat.add_sub_of_le g]

def clan : Plans := fun B _ r a => r+2^B*a
def start : Plans := fun _ _ _ _ => 0
def removed := loss (windows clan start)
theorem cost : Summable (mass removed) := paid clan start

theorem cousins {j k y m t z b : ℕ} (u : y<2^(j+1)) (h : k≤j)
    (l : 96≤j-k) (w : j≤(j-k)^8) (v : y∉removed j)
    (q : b≤k) (p : 95*b≤j-k)
    (a : z<2^(k+1)) (r : z%2^(k-b+1)=y%2^(k-b+1))
    (g : m≤j+1+(j-k+b)) (d : t+(j+1+(j-k+b)-m)<2^((j-k+b)/96)) :
    run y m≠run z t := by
  have e : j-(k-b)=j-k+b := by omega
  let c := z/2^(k-b+1)
  have o : c<2^((j-(k-b))/96) := by
    rw [e]
    apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
    rw [← pow_add]
    exact a.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have f : clan (k-b+1) (j-(k-b)) (y%2^(k-b+1)) c=z := by
    unfold clan c;rw [← r,Nat.mod_add_div]
  have i := delay clan start (t:=t) (m:=m) u (by omega : k-b≤j) (by omega)
    (w.trans (Nat.pow_le_pow_left (by omega) _)) v (by omega) o
    (Nat.zero_le _) (by unfold start;rw [e,zero_add];exact d)
  rwa [f] at i

theorem longer {j k y m t : ℕ} (u : y<2^(j+1)) (h : k≤j)
    (l : 96≤j-k) (w : j≤(j-k)^8) (v : y∉removed j)
    (g : m≤j+1+(j-k+min k ((j-k)/95)))
    (d : t+(j+1+(j-k+min k ((j-k)/95))-m)<2^((j-k+min k ((j-k)/95))/96)) :
    run y m≠run (y%2^(k+1)) t :=
  cousins (b:=min k ((j-k)/95)) u h l w v (min_le_left _ _) (by omega)
    (Nat.mod_lt _ (Nat.two_pow_pos _))
    (Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega))) g d

#print axioms paid
#print axioms delay
#print axioms cousins
#print axioms longer
end
end StripMultiAnchor
