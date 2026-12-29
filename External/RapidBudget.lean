import RapidClock
namespace RapidBudget
open Finset Classical CrossScale Clock24 FloorVisits RapidCut RapidPath LandingBudget
noncomputable section
variable {n x i b j M : ℕ}

def levels (n : ℕ) := Icc (bottom n) (2*bottom n)
def cheap (x b : ℕ) := ∃ t, Landing (2^b) x (run x t) t ∧ spent x t b ≤ 12061

theorem room (p : 2^60 ≤ n) : 100000*bottom n ≤ n := by
  have a := ample p
  unfold bottom;omega

theorem wide (h : bottom n ≤ b) : 20*n ≤ 2^(b-1) := by
  have a := big n
  have g : scale n+1 ≤ b-1 := by unfold bottom at h;omega
  have y := Nat.pow_le_pow_right (by decide : 0<2) g
  rw [pow_succ] at y
  omega

theorem early (p : i ≤ 5*n) (g : Landing (2^(3*bottom n)) x (run x i) i)
    (l : b ≤ 2*bottom n) : spent x i b ≤ 1 := by
  have c : i ≤ 2^bottom n :=
    (show i ≤ 2^scale n by have := big n;omega).trans
      (Nat.pow_le_pow_right (by decide) (by unfold bottom;omega))
  have t (j : ℕ) (m : j ∈ range i) :
      LandingBudget.fee (run x j) b ≤ (1:ℝ)/2^bottom n := by
    have h := g.2.2 j (mem_range.mp m)
    unfold LandingBudget.fee
    split
    · have u : 2^b*2^bottom n ≤ run x j := by
        rw [←pow_add];exact (Nat.pow_le_pow_right (by decide) (by omega)).trans h.le
      have z : 0<run x j := lt_trans (Nat.two_pow_pos _) h
      rw [div_le_div_iff₀ (Nat.cast_pos.mpr z) (pow_pos (by norm_num : (0:ℝ)<2) _),one_mul]
      exact_mod_cast u
    · exact (one_div_pos.mpr (pow_pos (by norm_num : (0:ℝ)<2) _)).le
  apply (sum_le_sum t).trans
  rw [sum_const,card_range,nsmul_eq_mul,←mul_div_assoc,mul_one,div_le_one (pow_pos (by norm_num : (0:ℝ)<2) _)]
  exact_mod_cast c

theorem many (p : 2^60 ≤ n) (a : x ≤ 2^n) (e : x ∉ PortResidualMask.blocked n)
    (q : 2^(3*bottom n-1) ≤ x) :
    (levels n).card ≤ 2*((levels n).filter (cheap x)).card := by
  let B := bottom n
  obtain ⟨i,w,h,_⟩ := landing p a e (show bottom n ≤ 3*B by unfold B;omega) q
  have r : 100000*B ≤ n := room p
  have t : charge n (3*B) ≤ 301500*B := by unfold charge;omega
  obtain ⟨k,l,f⟩ := enter a e (le_refl B) (by omega : 3*B≤n) h.2.1 (by omega)
  have m := LandingAverage.many (B:=levels n) (run x i) (3015*B)
    (by decide : 0<12060) (by unfold levels B;rw [Nat.card_Icc];omega)
  apply m.trans
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro b v
  obtain ⟨s,u⟩ := mem_filter.mp v
  obtain ⟨g,o⟩ := mem_Icc.mp s
  obtain ⟨j,y,d⟩ := FloorUnion.least (P:=fun j => run x j ≤ 2^b)
    ⟨k,f.trans (Nat.pow_le_pow_right (by decide) g)⟩
  have z := d k (f.trans (Nat.pow_le_pow_right (by decide) g))
  have v1 := early (by omega) h o
  have v2 : spent x (i+3015*B) b = spent x i b + spent (run x i) (3015*B) b := by
    unfold spent
    rw [sum_range_add]
    simp_rw [shifted]
  have v3 : spent x j b ≤ spent x (i+3015*B) b :=
    sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun _ _ _ => LandingBudget.nonneg ..)
  exact mem_filter.mpr ⟨s,j,⟨rfl,y,fun k hk =>
    Nat.lt_of_not_ge (fun z => (d k z).not_gt hk)⟩,by norm_num at u;linarith only [v1,v2,v3,u]⟩
#print axioms many
end
end RapidBudget
