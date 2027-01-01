import SieveLimit
namespace Q3Transfer
open RankAudit RankAudit.Clock Finset Filter Topology Q2Audit
open scoped Classical
noncomputable section

def earlyCost (Y X b d l : ℕ) :=
  (shell Y X b d).cost fun y => (early (tree y X b d) y l).card

def capCost (Y X b d : ℕ) :=
  (shell Y X b d).cost fun y => (cap (tree y X b d) X).card

def back (d y : ℕ) : ℕ → Finset ℕ
  | 0 => ∅
  | l+1 => insert y ((back d y l).biUnion fun z =>
      (range (3*d+2)).image fun e => (2^e*z-1)/3)

theorem backCard (d y l : ℕ) : (back d y l).card ≤ (3*d+3)^l := by
  induction l with
  | zero => simp [back]
  | succ l ih =>
    rw [back,pow_succ]
    refine (card_insert_le _ _).trans ?_
    have u : ((back d y l).biUnion fun z =>
        (range (3*d+2)).image fun e => (2^e*z-1)/3).card ≤ (3*d+3)^l*(3*d+2) := by
      refine card_biUnion_le.trans ?_
      refine le_trans (sum_le_sum (g:=fun _ => 3*d+2)
        (fun i _ => card_image_le.trans (card_range _).le)) ?_
      rw [sum_const, smul_eq_mul]
      exact Nat.mul_le_mul_right _ ih
    have : 1 ≤ (3*d+3)^l := Nat.one_le_pow _ _ (by omega)
    nlinarith

theorem memBack {x y d t l : ℕ} (o : x%2=1) (ht : t ≤ 3*d+1)
    (hr : clock x t < l) (e : run x t = y) (oy : y%2=1) : x ∈ back d y l := by
  induction l generalizing x t with
  | zero => omega
  | succ l ih =>
    rw [back]
    by_cases a : t=0
    · subst t; exact mem_insert.mpr (.inl e)
    obtain ⟨k,rk,ck⟩ := one x o
    have kt : k ≤ t := by
      by_contra! lt
      obtain ⟨j,ej⟩ := Nat.exists_eq_add_of_lt lt
      have b := (compose x t (j+1)).2
      rw [show t+(j+1)=k by omega,e,ck,clock,oy] at b
      have : 0 < clock x t := by cases t with
                                    | zero => omega
                                    | succ t => rw [clock,o];omega
      omega
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le kt
    obtain ⟨p,q⟩ := compose x k j
    rw [rk] at p
    rw [rk,ck] at q
    have h := ih (oddPart_is_odd (3*x+1) (by omega)) (show j ≤ 3*d+1 by omega)
      (by change clock (S x) j < l;omega) (p.symm.trans e)
    refine mem_insert.mpr (.inr (mem_biUnion.mpr ⟨S x,h,mem_image.mpr
      ⟨(3*x+1).factorization 2,mem_range.mpr ?_,?_⟩⟩))
    · let f := (3*x+1).factorization 2
      have eq : 2^f*S x=3*x+1 := Nat.ordProj_mul_ordCompl_eq_self _ _
      have st : step x = (3*x+1)/2 := by simp [step,o]
      have fp : 0 < f := Nat.prime_two.factorization_pos_of_dvd (by omega) (by omega)
      obtain ⟨m,em⟩ := Nat.exists_eq_add_of_le fp
      rw [em,pow_add,pow_one,mul_assoc] at eq
      have z := norm_run (S x) m
      rw [show 2^m*S x=step x by omega] at z
      have cm : clock x (m+1) = 1 := by rw [clock,o,z.2]
      by_contra! fail
      change 3*d+2 ≤ f at fail
      have lt : k < m+1 := by omega
      obtain ⟨v,ev⟩ := Nat.exists_eq_add_of_lt lt
      have b := (compose x k (v+1)).2
      rw [show k+(v+1)=m+1 by omega,cm,ck,rk,clock,show S x%2=1 from oddPart_is_odd _ (by omega)] at b
      omega
    · rw [show 2^((3*x+1).factorization 2)*S x=3*x+1 from Nat.ordProj_mul_ordCompl_eq_self _ _]
      omega

variable {Y X b n : ℕ}
theorem earlyBound (h : Regime Y X b n) (l : ℕ) :
    earlyCost Y X b (n+1) l ≤ (9:ℝ)^l*24*((n:ℝ)^(l+1)*(3/4:ℝ)^n) := by
  let w := shell Y X b (n+1)
  have le : earlyCost Y X b (n+1) l ≤ w.cost (fun _ => ((3*(n+1)+3)^l:ℕ)) := by
    refine Window.cost_mono fun y hy => Nat.cast_le.mpr (le_trans (card_le_card ?_) (backCard _ y l))
    intro x hx
    obtain ⟨a,r,lr,e⟩ := mem_filter.mp hx
    obtain ⟨c,o,s,_,ds,f⟩ := mem_tree.mp a
    by_cases small : l ≤ n+1
    · obtain ⟨t,rt,ct⟩ := realise x r o
      have u := timeBound h.high (mem_Ico.mp (mem_filter.mp hy).1).1
        (c.trans h.cap) (ct.trans_le (lr.le.trans small)) (rt.trans e)
      exact memBack o u (ct.trans_lt lr) (rt.trans e) (shell_odd hy)
    · obtain ⟨t,rt,ct⟩ := realise x s o
      have u := timeBound h.high (mem_Ico.mp (mem_filter.mp hy).1).1
        (c.trans h.cap) (ct.trans_le ds) (rt.trans f)
      exact memBack o u (by omega) (rt.trans f) (shell_odd hy)
  apply le.trans
  rw [Window.cost, sum_const,nsmul_eq_mul,mul_comm, mul_div_assoc]
  have a : (((3*(n+1)+3)^l:ℕ):ℝ) ≤ (9*(n:ℝ))^l := by
    exact_mod_cast Nat.pow_le_pow_left (show 3*(n+1)+3 ≤ 9*n by have := h.depth;omega) l
  apply (mul_le_mul a h.zeros (div_nonneg (Nat.cast_nonneg _) w.mass_nonneg : 0 ≤ w.zeroCost) (by positivity)).trans
  unfold Regime.decay
  rw [mul_pow,pow_succ]
  exact le_of_eq (by ring)

theorem capBound (h : Regime Y X b n) :
    capCost Y X b (n+1) ≤ Regime.decay n := by
  refine le_trans ?_ h.zeros
  rw [← Window.cost_one]
  apply Window.cost_mono
  intro y _
  suffices (cap (tree y X b (n+1)) X).card ≤ 1 by exact_mod_cast this
  apply card_le_one.mpr
  intro x hx z hz
  obtain ⟨m,c⟩ := mem_filter.mp hx
  obtain ⟨m',c'⟩ := mem_filter.mp hz
  obtain ⟨a,p,_⟩ := mem_tree.mp m
  obtain ⟨a',p',_⟩ := mem_tree.mp m'
  omega

theorem earlyLimit {Ys Xs bs : ℕ → ℕ}
    (h : ∀ᶠ n in atTop, Regime (Ys n) (Xs n) (bs n) n) (l : ℕ) :
    Tendsto (fun n => earlyCost (Ys n) (Xs n) (bs n) (n+1) l) atTop (𝓝 0) := by
  have q := (tendsto_pow_const_mul_const_pow_of_lt_one (l+1)
    (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num)).const_mul ((9:ℝ)^l*24)
  rw [mul_zero] at q
  exact tendsto_const_nhds.squeeze' q (Eventually.of_forall fun _ =>
    Window.cost_nonneg fun _ _ => Nat.cast_nonneg _) (h.mono fun _ a => earlyBound a l)
end
end Q3Transfer
#print axioms Q3Transfer.earlyLimit
#print axioms Q3Transfer.capBound
