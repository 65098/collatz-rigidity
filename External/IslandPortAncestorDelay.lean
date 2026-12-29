-- Lean 4.30.0-rc2. Pairwise delayed coalescence for truncated prefixes in the same word.
import IslandPortMenuHits
namespace IslandPortAncestorDelay
open IslandPortMenuFee IslandPortMenuPool IslandPortMultiAnchor StripAnchor CrossScale Clock24
open GuardSourceTower Filter Classical
noncomputable section

def C (_j W d : ℕ) := Finset.range (2^(bits W*d))
def Z (_j _W _d c : ℕ) : Table := fun B W r => orbit B W (r%2^c)
theorem fits : FitsBook C Z :=
  fun _ _ _ => ⟨(Finset.card_range _).le,fun _ _ B W _ => orbitFits B W _⟩
def bad := IslandPortMenuPool.loss C Z
theorem paid : Summable (mass bad) := IslandPortMenuPool.paid C Z fits

theorem delay {j W y k u m t : ℕ} (f : y<2^(j+1)) (v : y∉bad j)
    (w : 96≤W) (b : j≤W^8) (s : k+W≤u) (a : u≤j)
    (z : k+1<2^(bits W)) (l : m≤u+1+W)
    (d : t+(u+1+W-m)<2^(W/48)) :
    run (y%2^(u+1)) m ≠ run (y%2^(k+1)) t := by
  intro e
  let V : Finset ℕ := {u+1}
  have p : ∀ i∈V, W ≤ i ∧ i≤j+1 := by
    intro i h; have r : i=u+1 := Finset.mem_singleton.mp h;omega
  have q : sep W V := by
    intro i h r o
    have : i=u+1 := Finset.mem_singleton.mp h
    have : r=u+1 := Finset.mem_singleton.mp o
    omega
  have h : k+1∈C j W V.card := by simpa [C,V] using z
  obtain ⟨i,r,no⟩ := fails f v w b (Finset.singleton_nonempty _) p q h
  have g : i=u+1 := Finset.mem_singleton.mp r
  subst i
  apply no
  unfold hit Z orbit
  rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by omega : k+1≤u+1-W))]
  exact Finset.mem_image.mpr ⟨_,Finset.mem_range.mpr d,by
    rw [Clock24.shifted,← e,← Clock24.shifted,Nat.add_sub_of_le l]⟩

theorem broad : ∀ᶠ W : ℕ in atTop, W^8+1<2^(bits W) := by
  have s := tendsto_pow_const_div_const_pow_of_one_lt 8 (by norm_num : (1:ℝ)<2)
  obtain ⟨N,p⟩ := eventually_atTop.mp (s.eventually
    (gt_mem_nhds (by positivity : (0:ℝ)<1/(2*131072^8))))
  filter_upwards [eventually_ge_atTop (65536*(N+1))] with W l
  have h : N+1≤bits W := (Nat.le_div_iff_mul_le (by decide : 0<65536)).mpr
    (by rw [mul_comm];exact l)
  have r := p (bits W) (by omega)
  rw [div_lt_div_iff₀ (by positivity) (by positivity),one_mul] at r
  have e : W≤bits W*131072 := by unfold bits at *;omega
  have g : 1≤W^8 := Nat.one_le_pow _ _ (by omega)
  apply lt_of_le_of_lt (b:=(bits W)^8*(2*131072^8)) _ (by exact_mod_cast r)
  have u := Nat.pow_le_pow_left e 8
  rw [mul_pow] at u
  apply le_trans (show W^8+1≤W^8*2 by omega)
  exact (Nat.mul_le_mul_right 2 u).trans_eq (by ring)
#print axioms paid
#print axioms delay
#print axioms broad
end
end IslandPortAncestorDelay
