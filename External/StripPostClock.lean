-- Lean 4.30.0-rc2. Long or asynchronous coalescence forces a large, normalized additive correction.
import IslandPortAncestorDelay
import StripCousinPool
namespace StripPostClock
open StripAnchor IslandPortMenuPool IslandPortMenuFee IslandPortMultiAnchor IslandRestart
open OddCharge Clock24 CrossScale GuardSourceTower Classical
noncomputable section

def unit (W : ℕ) := W/384
def limit (W : ℕ) := 2^unit W
def radius (W : ℕ) := 2^(5*unit W)
def correction (x d : ℕ) := OddCharge.loss x d / 3^odds x d
def book (z W : ℕ) :=
  ((Finset.range (limit W) ×ˢ Finset.range (limit W)) ×ˢ
   (Finset.range (limit W) ×ˢ Finset.range (radius W))).image
    fun p => 2^p.1.1*run z p.1.2/3^p.2.1-p.2.2

theorem size (z W : ℕ) : (book z W).card≤2^(W/48) := by
  apply Finset.card_image_le.trans
  rw [Finset.card_product,Finset.card_product,Finset.card_product,Finset.card_range,Finset.card_range]
  unfold limit radius unit
  rw [← pow_add,← pow_add,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem decode {z W x t d : ℕ} (a : d<limit W) (b : t<limit W)
    (m : run x d=run z t) (s : correction x d<radius W) : x∈book z W := by
  have l := (StripLiftRisk.oddLe x d).trans_lt a
  apply Finset.mem_image.mpr
  refine ⟨((d,t),odds x d,correction x d), Finset.mem_product.mpr
    ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr a,Finset.mem_range.mpr b⟩,
     Finset.mem_product.mpr ⟨Finset.mem_range.mpr l,Finset.mem_range.mpr s⟩⟩,?_⟩
  dsimp only
  rw [← m]
  have e : 2^d*run x d=OddCharge.loss x d+3^odds x d*x := by
    exact (Nat.sub_add_cancel (ordered x d)).symm
  rw [e,Nat.add_mul_div_left _ _ (by positivity)]
  unfold correction;omega

theorem descent {W x d : ℕ} (a : d<limit W) (b : radius W≤correction x d) :
    ∃ i<d, First (4*unit W) x i ∧
      2^(4*unit W)*run x i ≤ x+i*2^(4*unit W) := by
  have h : ∃ i<d, Hit (4*unit W) x i := by
    by_contra! p
    have t := box p
    rw [mul_add] at t
    have e : OddCharge.loss x d ≤ 3^odds x d*(d*2^(4*unit W)) := by
      unfold OddCharge.loss base;omega
    have v := Nat.div_le_div_right (c:=3^odds x d) e
    rw [Nat.mul_div_cancel_left _ (by positivity)] at v
    have f := b.trans v
    have g := Nat.mul_lt_mul_of_pos_right a (Nat.two_pow_pos (4*unit W))
    unfold limit at g;rw [← pow_add,show unit W+4*unit W=5*unit W by omega] at g
    exact g.not_ge f
  let i := Nat.find h
  obtain ⟨l,u⟩ := Nat.find_spec h
  have e : ∀ j< i, ¬Hit (4*unit W) x j := fun j v q =>
    Nat.find_min h v ⟨lt_trans v l,q⟩
  refine ⟨i,l,⟨u,e⟩,?_⟩
  have g := (Nat.mul_le_mul_right (run x i) u).trans (box e)
  rw [mul_assoc] at g
  exact Nat.le_of_mul_le_mul_left g (by positivity)

def Z (_j _W _d c : ℕ) : Table := fun _ W r => book (r%2^c) W
def C := IslandPortAncestorDelay.C
def bad := IslandPortMenuPool.loss C Z
theorem fits : FitsBook C Z := fun _ _ _ =>
  ⟨(Finset.card_range _).le,fun _ _ _ _ _ => size _ _⟩
theorem paid : Summable (mass bad) := IslandPortMenuPool.paid C Z fits

theorem missed {j W y k u : ℕ} (f : y<2^(j+1)) (v : y∉bad j)
    (w : 96≤W) (b : j≤W^8) (s : k+W≤u) (a : u≤j)
    (z : k+1<2^(bits W)) :
    run (y%2^(u+1)) (u+1+W) ∉ book (y%2^(k+1)) W := by
  let V : Finset ℕ := {u+1}
  have p : ∀ i∈V, W≤ i ∧ i≤j+1 := by
    intro i h;have r : i=u+1 := Finset.mem_singleton.mp h;omega
  have q : sep W V := by
    intro i h r o
    have : i=u+1 := Finset.mem_singleton.mp h
    have : r=u+1 := Finset.mem_singleton.mp o
    omega
  have h : k+1∈C j W V.card := by simpa [C,IslandPortAncestorDelay.C,V] using z
  obtain ⟨i,r,no⟩ := fails f v w b (Finset.singleton_nonempty _) p q h
  have g : i=u+1 := Finset.mem_singleton.mp r
  subst i
  unfold hit Z at no
  rwa [Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by omega : k+1≤u+1-W))] at no

theorem necessary {j W y k u d t : ℕ} (f : y<2^(j+1)) (v : y∉bad j)
    (w : 96≤W) (b : j≤W^8) (s : k+W≤u) (a : u≤j) (z : k+1<2^(bits W))
    (p : d<limit W) (q : t<limit W)
    (m : run (y%2^(u+1)) (u+1+W+d)=run (y%2^(k+1)) t) :
    let x := run (y%2^(u+1)) (u+1+W)
    radius W≤correction x d ∧ ∃ i<d, First (4*unit W) x i ∧
      2^(4*unit W)*run x i ≤ x+i*2^(4*unit W) := by
  rw [shifted] at m
  have r : radius W≤correction (run (y%2^(u+1)) (u+1+W)) d :=
    le_of_not_gt fun h => missed f v w b s a z (decode p q m h)
  exact ⟨r,descent p r⟩
#print axioms decode
#print axioms descent
#print axioms paid
#print axioms necessary
end
end StripPostClock
