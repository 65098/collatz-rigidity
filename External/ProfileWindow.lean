import ProfileSmall
import RecordEncode

/-! A summable moving-window error, uniform over finite subsets.
Each fixed target in a base-16 band admits at most four odd parents. -/
namespace ProfileWindow
open Finset StreamEdge PeriodMoment SyracuseSmooth Q1Retention RecordEncode
noncomputable section
variable {x y r j : ℕ} {A : Finset ℕ}

def window (j x : ℕ) : Prop := x%2=1 ∧ 16^j ≤ x ∧ S x < 16^(j+1)

def price (j : ℕ) : ℝ := 64*C/(j:ℝ)^5 + 800*(9/16:ℝ)^j

theorem size (p : 0<x) (l : band x=r) : 16^r ≤ x ∧ x < 16^(r+1) := by
  have a := StreamMix.bounds p l
  rw [show 4*r+4=4*(r+1) by omega,pow_mul,pow_mul] at a
  exact a

theorem above (h : window j x) : j ≤ band x := by
  have a := h.2.1.trans_lt (size (by have := h.1; omega) rfl).2
  exact Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by decide : 1<16)).mp a)

theorem close (a : band x=r) (b : band y=r)
    (e : S x=S y) (u : x%2=1) (w : y%2=1) : digit x < digit y+4 := by
  by_contra! t
  have h := Nat.mul_le_mul_right (S x) (Nat.pow_le_pow_right (by decide : 0<2) t)
  rw [(digit_spec u).2] at h
  have d := (size (by omega) a).2
  rw [pow_succ'] at d
  rw [pow_add, mul_comm (2^digit y),mul_assoc,e,(digit_spec w).2] at h
  have z := (size (by omega) b).1
  omega

theorem count (p : ∀ x ∈ A, window j x) (a : ∀ x ∈ A, band x=r) :
    A.card ≤ 16^(j+1)*4 := by
  apply le_trans _ (card_product (range (16^(j+1))) (range 4) |>.trans
    (by rw [card_range,card_range])).le
  apply card_le_card_of_injOn (fun x => (S x,digit x%4))
  · intro x h
    exact mem_product.mpr ⟨mem_range.mpr (p x h).2.2,
      mem_range.mpr (Nat.mod_lt _ (by decide))⟩
  intro x hx y hy e
  obtain ⟨f,g⟩ := Prod.mk.inj e
  have u := (p x hx).1
  have w := (p y hy).1
  have l := close (a x hx) (a y hy) f u w
  have m := close (a y hy) (a x hx) f.symm w u
  have z := (digit_spec u).2
  rw [show digit x=digit y by omega,f,(digit_spec w).2] at z
  omega

theorem near (l : 1≤j) (p : ∀ x ∈ A, window j x) (a : ∀ x ∈ A, band x=r) :
    ∑ x ∈ A, |v j x - mass x| ≤ 32*err j := by
  by_cases h : A.Nonempty
  · obtain ⟨x,m⟩ := h
    have q := (above (p x m)).trans_eq (a x m)
    have t (y) (n : y∈A) := StreamMix.bounds (by have := (p y n).1; omega) (a y n)
    have z := StreamMix.compare (StreamMix.room (l.trans q) (by omega : r+2 ≤ r+3))
      (S:=A) (fun y n => (t y n).2.le) l (by omega)
    have w (y) (n : y∈A) :
        |v j y - mass y| ≤ |rho (r+2) y - rho j y| / (2:ℝ)^(4*r) := by
      rw [v,mass,depth,a y n,←sub_div,abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) y),abs_sub_comm]
      apply div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
      exact_mod_cast (t y n).1
    apply (sum_le_sum w).trans
    rw [←sum_div,div_le_iff₀ (by positivity)]
    apply z.trans
    rw [pow_add]
    exact le_of_eq (by ring)
  rw [not_nonempty_iff_eq_empty.mp h,sum_empty]
  unfold err C
  positivity

theorem point (p : window j x) :
    |v j x - mass x| ≤ 10*(3/16:ℝ)^(band x) := by
  have a : (16:ℝ)^band x ≤ x := by
    exact_mod_cast (size (by have := p.1;omega) rfl).1
  have b : v j x ≤ (3/16:ℝ)^band x := by
    rw [v,div_pow]
    apply (div_le_div_of_nonneg_left (pos ..) (by positivity) a).trans
    exact div_le_div_of_nonneg_right ((ceiling j x).trans
      (pow_le_pow_right₀ (by norm_num) (above p))) (by positivity)
  apply (abs_sub _ _).trans
  rw [abs_of_nonneg (v_nonneg ..),abs_of_nonneg (ProfileSmall.positive x)]
  linarith only [ProfileSmall.point x,b]

theorem far {f : ℕ → ℝ} (q : ∀ x, window j x → f x ≤ 10*(3/16:ℝ)^(band x))
    (p : ∀ x ∈ A, window j x) (a : ∀ x ∈ A, band x=2*j+r) :
    ∑ x ∈ A, f x ≤ 640*(9/16:ℝ)^j*(3/16:ℝ)^r := by
  have b : (A.card:ℝ) ≤ 16^(j+1)*4 := by exact_mod_cast count p a
  have u (x) (m : x∈A) : f x ≤ 10*(3/16:ℝ)^(2*j+r) := by
    simpa only [a x m] using q x (p x m)
  apply (sum_le_sum u).trans
  rw [sum_const,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right b (by positivity)).trans
  rw [pow_succ (16:ℝ),pow_add,pow_mul,show (9/16:ℝ) = 16*(3/16)^2 by norm_num,mul_pow]
  exact le_of_eq (by ring)

theorem distant {f : ℕ → ℝ} (q : ∀ x, window j x → f x ≤ 10*(3/16:ℝ)^(band x))
    (p : ∀ x ∈ A, window j x) (a : ∀ x ∈ A, 2*j ≤ band x) :
    ∑ x ∈ A, f x ≤ 800*(9/16:ℝ)^j := by
  let k := fun x => band x - 2*j
  let T := A.image k
  rw [←sum_fiberwise_of_maps_to (g:=k) (t:=T) (fun _ hx => mem_image_of_mem k hx)]
  apply le_trans (b:=∑ r ∈ T, 640*(9/16:ℝ)^j*(3/16:ℝ)^r)
  · apply sum_le_sum
    intro r _
    apply far q (fun _ m => p _ (mem_filter.mp m).1)
    intro x m
    obtain ⟨h,u⟩ := mem_filter.mp m
    have := a x h
    unfold k at u
    omega
  rw [←mul_sum]
  have b : (0:ℝ) ≤ 3/16 := by norm_num
  have c : (3/16:ℝ) < 1 := by norm_num
  have t := (summable_geometric_of_lt_one b c).sum_le_tsum T
    (fun _ _ => by positivity)
  rw [tsum_geometric_of_lt_one b c] at t
  apply (mul_le_mul_of_nonneg_left t (by positivity : (0:ℝ)≤640*(9/16:ℝ)^j)).trans
  have z : (0:ℝ)≤(9/16:ℝ)^j := by positivity
  linarith only [z]

theorem bound (l : 1≤j) (p : ∀ x ∈ A, window j x) :
    ∑ x ∈ A, |v j x - mass x| ≤ price j := by
  rw [←sum_filter_add_sum_filter_not A (fun x => band x < 2*j)]
  apply add_le_add _ (distant (fun _ h => point h) (fun _ m => p _ (mem_filter.mp m).1)
    (fun _ m => le_of_not_gt (mem_filter.mp m).2))
  let V := A.filter (fun x => band x < 2*j)
  have g : Set.MapsTo band V (range (2*j)) := fun _ m => mem_range.mpr (mem_filter.mp m).2
  rw [←sum_fiberwise_of_maps_to g]
  apply le_trans (b:=∑ _ ∈ range (2*j), 32*err j)
  · apply sum_le_sum
    intro r _
    exact near l (fun _ m => p _ (mem_filter.mp (mem_filter.mp m).1).1)
      (fun _ m => (mem_filter.mp m).2)
  rw [sum_const,nsmul_eq_mul,card_range,err]
  push_cast
  have z : (0:ℝ)<j := by positivity
  exact le_of_eq (by field_simp; ring)

theorem paid : Summable price := by
  have a := (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 5)).mul_left (64*C)
  have b := summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 9/16) (by norm_num)
  simpa only [price,←mul_div_assoc,mul_one] using a.add (b.mul_left 800)

theorem total (p : ∀ x ∈ A, window j x) :
    ∑ x ∈ A, |v j x - mass x| ≤ price j := by
  by_cases l : 1≤j
  · exact bound l p
  have z := distant (f:=fun x => |v j x - mass x|) (fun _ h => point h) p (fun _ _ => by omega)
  simp only [show j=0 by omega,price,Nat.cast_zero,zero_pow (by decide : 5≠0),
    div_zero,zero_add] at z ⊢
  exact z

theorem massBound (p : ∀ x ∈ A, window j x) :
    ∑ x ∈ A, mass x ≤ 64*(j:ℝ)+800*(9/16:ℝ)^j := by
  rw [←sum_filter_add_sum_filter_not A (fun x => band x < 2*j)]
  apply add_le_add
  · let V := A.filter (fun x => band x < 2*j)
    have g : Set.MapsTo band V (range (2*j)) := fun _ m => mem_range.mpr (mem_filter.mp m).2
    rw [←sum_fiberwise_of_maps_to g]
    apply le_trans (b:=∑ _ ∈ range (2*j), (32:ℝ))
    · exact sum_le_sum fun _ _ => ProfileSmall.row fun _ m => (mem_filter.mp m).2
    rw [sum_const,nsmul_eq_mul,card_range]
    push_cast
    exact le_of_eq (by ring)
  apply distant _ (fun _ m => p _ (mem_filter.mp m).1)
    (fun _ m => le_of_not_gt (mem_filter.mp m).2)
  exact fun x _ => (ProfileSmall.point x).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))

theorem vBound (p : ∀ x ∈ A, window j x) :
    ∑ x ∈ A, v j x ≤ price j + (64*(j:ℝ)+800*(9/16:ℝ)^j) := by
  apply le_trans _ (add_le_add (total p) (massBound p))
  rw [←sum_add_distrib]
  exact sum_le_sum fun x _ => sub_le_iff_le_add.mp (le_abs_self _)

#print axioms count
#print axioms near
#print axioms distant
#print axioms total
#print axioms paid
#print axioms vBound
end
end ProfileWindow
