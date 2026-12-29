-- Lean 4.30.0-rc2. One summable list for all moving middle blocks and all descendants.
import StripOffset
namespace StripParents
open StripOffset CrossScale Clock24 Classical GuardSourceTower
noncomputable section

def cut (h n : ℕ) := h-n-10*(h.log2+1)
def offsets (h n i d : ℕ) :=
  watch 0 (2^i*d+1) (h+1) (cut h n) ∪ watch (2^i*d) 1 (h+1) (cut h n)
def row (h n i : ℕ) := (Finset.range (2^n)).biUnion (offsets h n i)
def marks (h : ℕ) :=
  (Finset.range (h/8+1)).biUnion fun n => (Finset.range (h+1)).biUnion (row h n)

theorem single {h n : ℕ} (l : n≤h/8) (v : 1024≤h) (i : ℕ) :
    (row h n i).card≤16*(h+1)^3*2^(h-10*(h.log2+1)) := by
  have m : 10≤h.log2 := (Nat.le_log2 (by omega : h≠0)).mpr v
  have a (j : ℕ) (e : 10≤j) : 20*(j+1)≤2^j := by
    induction j,e using Nat.le_induction with
    | base => decide
    | succ j _ ih => rw [pow_succ];omega
  have z := (a _ m).trans (Nat.log2_self_le (by omega : h≠0))
  have f : cut h n≤h := by unfold cut;omega
  have c (x y : ℕ) : (watch x y (h+1) (cut h n)).card≤8*(h+1)^3*2^(cut h n) := by
    apply (count _ _ (by omega : cut h n≤h+1)).trans
    gcongr
  apply Finset.card_biUnion_le.trans
  calc
    _ ≤ ∑ _d∈Finset.range (2^n), 16*(h+1)^3*2^(cut h n) := by
      apply Finset.sum_le_sum
      intro d _
      apply (Finset.card_union_le _ _).trans
      exact (Nat.add_le_add (c _ _) (c _ _)).trans_eq (by ring)
    _ = _ := by
      rw [Finset.sum_const,Finset.card_range,smul_eq_mul,mul_left_comm,← pow_add]
      rw [show n+cut h n=h-10*(h.log2+1) by unfold cut;omega]

theorem paidAt {h : ℕ} (l : 1024≤h) : (marks h).card*(h+1)^2≤2^h := by
  let C := 16*(h+1)^3*2^(h-10*(h.log2+1))
  have f : (marks h).card≤(h+1)*((h+1)*C) := by
    apply Finset.card_biUnion_le.trans
    apply le_trans _ (Nat.mul_le_mul_right ((h+1)*C) (show h/8+1≤h+1 by omega))
    conv_rhs => rw [← Finset.card_range (h/8+1),← smul_eq_mul,← Finset.sum_const]
    apply Finset.sum_le_sum
    intro n g
    apply Finset.card_biUnion_le.trans
    conv_rhs => rw [← Finset.card_range (h+1),← smul_eq_mul,← Finset.sum_const]
    exact Finset.sum_le_sum (fun i _ => single (Nat.le_of_lt_succ (Finset.mem_range.mp g)) l i)
  have m : 10≤h.log2 := (Nat.le_log2 (by omega : h≠0)).mpr l
  have a (j : ℕ) (e : 10≤j) : 10*(j+1)≤2^j := by
    induction j,e using Nat.le_induction with
    | base => decide
    | succ j _ ih => rw [pow_succ];omega
  have z := (a _ m).trans (Nat.log2_self_le (by omega : h≠0))
  calc
    _ ≤ (h+1)*((h+1)*C)*(h+1)^2 := Nat.mul_le_mul_right _ f
    _ = 2^(h-10*(h.log2+1))*(2^4*(h+1)^7) := by unfold C;ring
    _ ≤ 2^(h-10*(h.log2+1))*(2^4*(2^(h.log2+1))^7) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.lt_log2_self (n:=h)) 7))
    _ ≤ 2^h := by
      rw [← pow_mul,← pow_add,← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)

theorem paid : Summable (mass marks) := by
  have v : Summable (fun h : ℕ => 1/((h:ℝ)+1)^2) := by
    simpa using (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by decide : 1<2))
  apply (summable_nat_add_iff 1024).mp
  apply Summable.of_nonneg_of_le (fun i => by unfold mass;positivity) _ ((summable_nat_add_iff 1024).mpr v)
  intro i
  unfold mass
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast (paidAt (by omega : 1024≤ i+1024)).trans (Nat.pow_le_pow_right
    (by decide : 0<2) (Nat.le_succ (i+1024)))

theorem avoid {h i n r t u a b m k : ℕ}
    (p : n≤h/8) (s : i+n≤h)
    (l : t<2^n) (v : u<2^n)
    (z : r+2^i*t<2^(h+1)) (Z : r+2^i*u<2^(h+1))
    (f : r+2^i*t∉marks h) (F : r+2^i*u∉marks h)
    (m0 : m≤cut h n) (k0 : k≤cut h n)
    (c : run (r+2^i*t) m≠run (r+2^i*u+1) k) :
    run (r+2^i*t+2^(h+1)*a) m≠run (r+2^i*u+1+2^(h+1)*b) k := by
  have clear {x d : ℕ} (q : x∉marks h) (j : d<2^n) : x∉offsets h n i d := by
    intro e
    exact q (Finset.mem_biUnion.mpr ⟨n,Finset.mem_range.mpr (by omega),
      Finset.mem_biUnion.mpr ⟨i,Finset.mem_range.mpr (by omega),
        Finset.mem_biUnion.mpr ⟨d,Finset.mem_range.mpr j,e⟩⟩⟩)
  have scale {d : ℕ} (j : d<2^n) : 2^i*d<2^h := by
    have w := Nat.mul_lt_mul_of_pos_left j (Nat.two_pow_pos i)
    rw [← pow_add] at w
    exact w.trans_le (Nat.pow_le_pow_right (by decide) s)
  have sh : cut h n≤h := by unfold cut;omega
  rcases le_total t u with e|e
  · have j := show u-t<2^n by omega
    have y := clear f j
    have step : r+2^i*t+(2^i*(u-t)+1)=r+2^i*u+1 := by have := Nat.mul_le_mul_left (2^i) e;rw [Nat.mul_sub];omega
    have x := StripOffset.avoid (A:=0) (B:=2^i*(u-t)+1) (t:=a) (u:=b)
      z (fun h => y (Finset.mem_union_left _ h)) m0 k0 sh (Nat.zero_le _) (scale j)
      (by rw [step,add_zero];exact c)
    rwa [step,add_zero] at x
  have j := show t-u<2^n by omega
  have y := clear F j
  have step : r+2^i*u+2^i*(t-u)=r+2^i*t := by have := Nat.mul_le_mul_left (2^i) e;rw [Nat.mul_sub];omega
  have x := StripOffset.avoid (A:=2^i*(t-u)) (B:=1) (t:=a) (u:=b)
    Z (fun h => y (Finset.mem_union_right _ h)) m0 k0 sh (scale j).le (Nat.two_pow_pos _)
    (by rw [step];exact c)
  rwa [step] at x
#print axioms paidAt
#print axioms paid
#print axioms avoid
end
end StripParents
