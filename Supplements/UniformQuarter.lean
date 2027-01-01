import UniformWindow
namespace UniformQuarter
open ActiveWalk Finset Filter
open UniformBarrier (loss acc)
noncomputable section

def cap (K : ℕ) (s : S) := if s.1≤K then loss K s else (K:ℝ)^2

theorem step (K : ℕ) (p : 1≤K) (s : S) :
    cap K s ≤ mean (cap K) s + flag K s := by
  have a : (1:ℝ) ≤ K := by exact_mod_cast p
  have b := UniformBarrier.one K a s
  by_cases e : s=dead
  · subst s
    rw [mean,show L dead=dead by decide,show R dead=dead by decide]
    simp [flag]
  by_cases f : s.1≤K
  · have m (x : S) : loss K x ≤ cap K x := by
      unfold cap
      split
      · exact le_rfl
      unfold loss
      nlinarith [sq_nonneg ((K:ℝ)-x.1)]
    rw [cap,if_pos f,flag,if_pos ⟨e,f⟩,mean]
    rw [live,if_neg e,mean] at b
    linarith [m (L s),m (R s)]
  have m (x : S) (h : K≤x.1) : cap K x = (K:ℝ)^2 := by
    unfold cap
    split
    · have v : x.1=K := by omega
      unfold loss
      rw [v];ring
    rfl
  rw [mean,m _ (by omega),m (L s) (by unfold L;split <;> simp only <;> omega),
    m (R s) (by unfold R;split_ifs <;> simp only <;> omega)]
  simp [flag,f]

theorem compare (D : ℝ) (p : 2≤D) (K : ℕ) (a : 1≤K) (s : S) :
    loss (D*K^2) s ≤ (D^2*K^2)*cap K s := by
  have k : (1:ℝ) ≤ K := by exact_mod_cast a
  unfold cap loss
  split
  · rename_i h
    have l : (s.1:ℝ)≤K := by exact_mod_cast h
    have u : (2:ℝ) ≤ D*K := by nlinarith
    have v : (2:ℝ) ≤ D*(2*K-s.1) := by nlinarith
    have r := mul_le_mul_of_nonneg_left v (show 0≤D*K^2*s.1 by have : 0≤D := le_trans (by norm_num) p; positivity)
    nlinarith [sq_nonneg (s.1:ℝ)]
  nlinarith [sq_nonneg (D*K^2-s.1)]

theorem telescope (f g : S → ℝ) (m : ∀ s, f s ≤ mean f s + g s)
    (t n : ℕ) (s : S) :
    tree f t s ≤ tree f (t+n) s + ∑ i ∈ range n, tree g (t+i) s := by
  induction t generalizing s with
  | zero =>
    simp only [zero_add]
    induction n generalizing s with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ']
      simp only [tree,mean,add_div,sum_add_distrib,←sum_div]
      have e := m s
      unfold mean at e
      simp only [tree] at ih
      linarith [ih (L s),ih (R s)]
  | succ t ih =>
    simp only [Nat.succ_add,tree,mean,add_div,sum_add_distrib,←sum_div]
    linarith [ih (L s),ih (R s)]

theorem scale {f g : S → ℝ} (c : ℝ) (w : ∀ s, f s≤c*g s) (n : ℕ) (s : S) :
    tree f n s ≤ c * tree g n s := by
  induction n generalizing s with
  | zero => exact w _
  | succ n ih =>
    simp only [tree,mean]
    linarith [ih (L s),ih (R s)]

theorem lower (K : ℕ) (p : 1≤K) (D : ℝ) (q : 2≤D)
    (n : ℕ) (z : acc (n+1) ≤ D*K^2) :
    1 ≤ D * tree (cap K) (n+1) peak := by
  have k : (1:ℝ)≤K := by exact_mod_cast p
  have r : 1≤D*K^2 := one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ k)
  have u := telescope _ _ (UniformBarrier.one (D*K^2) r) 1 n peak
  have a : tree (loss (D*K^2)) 1 peak = 2*(D*K^2)-1 := by
    norm_num [tree,mean,loss,L,R,peak]
  rw [a,add_comm 1 n] at u
  unfold acc at z
  rw [sum_range_succ',UniformBarrier.start] at z
  simp only [UniformBarrier.identify] at z
  simp_rw [add_comm 1] at u
  have v := scale _ (compare D q K p) (n+1) peak
  apply le_of_mul_le_mul_left _ (by linarith : 0<D*K^2)
  linarith

theorem drop (K : ℕ) (p : 1≤K) (t n : ℕ) :
    tree (cap K) t peak ≤ (K:ℝ)^2*UniformBarrier.frac (t+n) +
      ∑ i ∈ range n, rate K (t+i) := by
  simp only [UniformBarrier.identify,event]
  apply (telescope _ _ (step K p) t n peak).trans
  apply add_le_add_left
  apply scale
  intro s
  by_cases e : s=dead
  · subst s; simp [cap,live,dead,loss]
  rw [live,if_neg e,mul_one,cap]
  split
  · unfold loss;nlinarith [sq_nonneg ((K:ℝ)-s.1)]
  exact le_rfl

theorem increase {k l : ℕ} (p : k≤l) (n : ℕ) : rate k n ≤ rate l n := by
  rw [event,event]
  apply le_trans (scale (g:=flag l) 1 _ n peak) (by simp [peak])
  intro s
  unfold flag
  split_ifs <;> first | norm_num;done | grind

theorem tail (W : ℕ → ℕ) (w : Monotone W) (s : Summable (fun n => rate (W n) n))
    (t K : ℕ) (p : 1≤K) (h : K≤W t) :
    tree (cap K) t peak ≤ ∑' i, rate (W (i+t)) (i+t) := by
  have f := UniformBarrier.quartic.tendsto_atTop_zero.const_mul ((K:ℝ)^2)
  have e := f.add_const (∑' i, rate (W (i+t)) (i+t))
  rw [mul_zero,zero_add] at e
  apply ge_of_tendsto e
  apply Eventually.of_forall
  intro j
  apply (drop K p t (UniformBarrier.depth j)).trans
  apply add_le_add
  · exact mul_le_mul_of_nonneg_left (UniformBarrier.decreasing (by omega)) (by positivity)
  apply le_trans _ (((summable_nat_add_iff t).mpr s).sum_le_tsum (range (UniformBarrier.depth j))
    (fun _ _ => by unfold rate;positivity))
  apply sum_le_sum
  intro i _
  rw [Nat.add_comm t i]
  exact increase (h.trans (w (by omega))) _

theorem critical (W : ℕ → ℕ) (w : Monotone W) (s : Summable (fun n => rate (W n) n)) :
    ∀ᶠ t in atTop, (W t)^4 < t := by
  obtain ⟨C,c,v⟩ := allBad
  let D := 2+3*C
  have d : 2≤D := by unfold D;linarith
  have l := (tendsto_sum_nat_add (fun n => rate (W n) n)).const_mul D
  rw [mul_zero] at l
  filter_upwards [l.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1)),eventually_ge_atTop 1] with t b z
  by_contra! bad
  have a : 1≤W t := by
    by_contra! e
    rw [show W t=0 by omega] at bad
    norm_num at bad
    omega
  have k : (1:ℝ)≤W t := by exact_mod_cast a
  have u := UniformBarrier.partialUpper c v ((W t)^2)
  have m : t≤(W t^2+1)^2 := by nlinarith
  have g := (UniformBarrier.mono m).trans u
  push_cast at g
  have r : acc t ≤ D*(W t:ℝ)^2 := by unfold D;nlinarith
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t≠0)
  exact b.not_ge ((lower _ a D d _ r).trans (mul_le_mul_of_nonneg_left
    (tail W w s _ _ a le_rfl) (by linarith)))
end
end UniformQuarter
#print axioms UniformQuarter.step
#print axioms UniformQuarter.compare
#print axioms UniformQuarter.telescope
#print axioms UniformQuarter.scale
#print axioms UniformQuarter.lower
#print axioms UniformQuarter.drop
#print axioms UniformQuarter.increase
#print axioms UniformQuarter.tail
#print axioms UniformQuarter.critical
