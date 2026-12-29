-- Lean 4.30.0-rc2. One list rules out short meetings for every pair of lifts.
import StripLiftRisk
import DepthTree
namespace StripLiftCount
open StripLiftRisk CrossScale Clock24 Classical GuardSourceTower
noncomputable section

def bucket (H i j : ℕ) := (Finset.range (2^H)).filter (Risk H i j)
def cells (T : ℕ) := Finset.range (T+1) ×ˢ Finset.range (T+1)
def watch (H T : ℕ) := (cells T).biUnion fun p => bucket H p.1 p.2
def stop (h : ℕ) := h-5*(h.log2+1)
def noise (h : ℕ) := watch (h+1) (stop h)

theorem one {H i j : ℕ} (q : max i j≤H) :
    (bucket H i j).card ≤ 2^(max i j)*(8*(max i j+1)) := by
  let M := max i j
  let c := 8*(M+1)
  have sep {x y : ℕ} (a : x∈bucket H i j) (b : y∈bucket H i j) (l : x<y)
      (r : x%2^M=y%2^M) (e : c*x/2^H=c*y/2^H) : False := by
    have v := distance q l (Finset.mem_filter.mp a).2 (Finset.mem_filter.mp b).2 r
    change 2^H≤c*(y-x) at v
    rw [Nat.mul_sub] at v
    have u := Nat.mod_add_div (c*x) (2^H)
    have w := Nat.mod_add_div (c*y) (2^H)
    rw [e] at u
    have := Nat.mod_lt (c*y) (Nat.two_pow_pos H)
    omega
  rw [← Finset.card_range (2^max i j),← Finset.card_range (8*(max i j+1)),← Finset.card_product]
  apply Finset.card_le_card_of_injOn (fun x => (x%2^M,c*x/2^H))
  · intro x a
    refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (Nat.two_pow_pos _)),
      Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr ?_)⟩
    exact Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp (Finset.mem_filter.mp a).1)
      (by positivity : 0<c)
  intro x a y b e
  have d : x%2^M=y%2^M := congrArg Prod.fst e
  have f : c*x/2^H=c*y/2^H := congrArg Prod.snd e
  rcases lt_trichotomy x y with l|l|l
  · exact (sep a b l d f).elim
  · exact l
  exact (sep b a l d.symm f.symm).elim

theorem count {H T : ℕ} (l : T≤H) :
    (watch H T).card≤8*(T+1)^3*2^T := by
  apply Finset.card_biUnion_le.trans
  calc
    _ ≤ ∑ _p∈cells T, 2^T*(8*(T+1)) := by
      apply Finset.sum_le_sum
      intro p a
      have b := Finset.mem_product.mp a
      have m : max p.1 p.2≤T := max_le (Nat.le_of_lt_succ (Finset.mem_range.mp b.1))
        (Nat.le_of_lt_succ (Finset.mem_range.mp b.2))
      apply (one (m.trans l)).trans
      exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) m) (by omega)
    _ = _ := by simp only [cells,Finset.sum_const,smul_eq_mul,Finset.card_product,Finset.card_range];ring

theorem avoid {h x i j t u : ℕ} (q : x<2^(h+1)) (w : x∉noise h)
    (l : i≤stop h) (r : j≤stop h) (b : run x i ≠ run (x+1) j) :
    run (x+2^(h+1)*t) i ≠ run (x+2^(h+1)*u+1) j := by
  intro a
  rw [Nat.add_right_comm] at a
  have m : stop h≤h := Nat.sub_le _ _
  have v := projection (H:=h+1) (by omega) (by omega) b a
  exact w (Finset.mem_biUnion.mpr ⟨(i,j),Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le l),Finset.mem_range.mpr (Nat.lt_succ_of_le r)⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr q,v⟩⟩)

theorem estimate {h : ℕ} (l : 128≤h) : mass noise h ≤ 4*(1/((h:ℝ)+1)^2) := by
  have m : 7≤h.log2 := (Nat.le_log2 (by omega : h≠0)).mpr l
  have u (n : ℕ) (e : 7≤n) : 5*(n+1)≤2^n := by
    induction n,e using Nat.le_induction with
    | base => decide
    | succ n _ ih => rw [Nat.pow_succ];omega
  have z := (u _ m).trans (Nat.log2_self_le (by omega : h≠0))
  have b := count (H:=h+1) (T:=stop h) (by unfold stop;omega)
  have v : (noise h).card*(h+1)^2≤4*2^(h+1) := by
    calc
      _ ≤ 8*(h+1)^3*2^(stop h)*(h+1)^2 := by
        apply Nat.mul_le_mul_right
        apply b.trans
        gcongr
        exact Nat.sub_le _ _
      _ = 8*2^(stop h)*(h+1)^5 := by ring
      _ ≤ 8*2^(stop h)*(2^(h.log2+1))^5 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.lt_log2_self (n:=h)) 5)
      _ = _ := by
        rw [← pow_mul, mul_assoc 8,← pow_add, show stop h+(h.log2+1)*5=h by unfold stop;omega,pow_succ 2 h];ring
  unfold mass
  rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast v

theorem paid : Summable (mass noise) := by
  have z : Summable (fun h : ℕ => 1/((h:ℝ)+1)^2) := by
    simpa using (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by decide : 1<2))
  apply (summable_nat_add_iff 128).mp
  apply Summable.of_nonneg_of_le (fun i => by unfold mass;positivity) _
    ((summable_nat_add_iff 128).mpr (z.mul_left 4))
  exact fun i => estimate (by omega)
#print axioms count
#print axioms avoid
#print axioms paid
end
end StripLiftCount
