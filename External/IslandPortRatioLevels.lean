-- Lean 4.30.0-rc2. Each sampled height pays only the residual gap.
import IslandPortRatioChain
namespace IslandPortRatioLevels
open IslandPortRatioRelay IslandPortRatioChain GuardDualTable GuardLinkFan GuardLinkSuffix GuardLinkTotal
open ForestPivotPacking StripTriStamp StripTriGraph Finset Classical
noncomputable section
variable {n : ℕ}
def fee (n H h : ℕ) := (16*2^(H-h)+2)/radix n+1
theorem width {S : Finset ℕ} {f : ℕ → ℤ} {A R : ℕ} (a : 0<R)
    (d : ∀ i∈S, (R:ℤ) ∣ f i) (p : ∀ i∈S, ∀ j∈S, |f i-f j|≤A) :
    (S.image f).card ≤ A/R+1 := by
  let Y := S.image f
  by_cases h : Y.Nonempty
  · let m := Y.min' h
    obtain ⟨k,u,e⟩ := mem_image.mp (show m∈S.image f from min'_mem _ _)
    have q : ∀ x∈Y, ∃ i : ℕ, i≤A/R ∧ x=m+R*i := by
      intro x t
      have l : m≤x := min'_le _ _ t
      obtain ⟨i,b,rfl⟩ := mem_image.mp t
      have r := (abs_le.mp (p i b k u)).2
      rw [e] at r
      have v : (R:ℤ)∣f i-m := e ▸ dvd_sub (d i b) (d k u)
      obtain ⟨z,g⟩ := v
      have w : 0≤z := nonneg_of_mul_nonneg_right (by omega : (0:ℤ)≤R*z) (by exact_mod_cast a)
      refine ⟨z.toNat,(Nat.le_div_iff_mul_le a).mpr ?_,?_⟩
      · rw [mul_comm];exact_mod_cast (by rw [Int.toNat_of_nonneg w];omega : (R:ℤ)*(z.toNat:ℤ)≤A)
      rw [Int.toNat_of_nonneg w];omega
    choose! g v t using q
    rw [← card_range (A/R+1)]
    exact card_le_card_of_injOn g (fun _ r => mem_range.mpr (Nat.lt_succ_of_le (v _ r)))
      (fun i b j c f => (t i b).trans ((congrArg (fun r : ℕ => m+(R:ℤ)*r) f).trans (t j c).symm))
  change Y.card≤_
  simp [not_nonempty_iff_eq_empty.mp h]

variable {P : ℕ → Port n} {i : ℕ → ℕ}
def tight (P : ℕ → Port n) (i : ℕ → ℕ) (H v w : ℕ) :=
  Tight n H (dx (P v) (i v)-dx (P w) (i w))
def layer (P : ℕ → Port n) (i : ℕ → ℕ) (V : Finset ℕ) (h : ℕ) (f : ℕ → ℤ) :=
  ∀ v∈V, ∀ w∈V, ∃ T : Link (P v) (P w) h,
    dz (P v) (i v) T.j T.b=f v ∧ dz (P w) (i w) T.k T.c=f w

-- A layer can depend on earlier labels. The remaining cost is a uniform bound.
inductive Schedule (P : ℕ → Port n) (i : ℕ → ℕ) (k : ℕ) : Finset ℕ → ℕ → ℕ → Prop where
  | last {V H} : Schedule P i k V H (fee n H k)
  | step {V H h b} (f : ℕ → ℤ) (r : layer P i V h f)
      (a : ∀ y∈V.image f, Schedule P i k (V.filter fun v => f v=y) h b) :
      Schedule P i k V H (fee n H h*b)

theorem cost {V : Finset ℕ} {k H b : ℕ} (a : 2^128≤n)
    (r : Schedule P i k V H b) (d : ∀ v∈V, Valid (P v) (i v))
    (u : ∀ v∈V, ∀ w∈V, tight P i H v w)
    (e : ∀ v∈V, ∀ w∈V, ∀ h, tight P i h v w → |(v:ℤ)-w| ≤ 16*(2:ℤ)^(h-k)+2)
    (z : ∀ v∈V, ∀ w∈V, v%radix n=w%radix n) : V.card≤b := by
  have rad : 0<radix n := Nat.two_pow_pos _
  induction r with
  | @last V H =>
    by_cases q : V.Nonempty
    · obtain ⟨x,s⟩ := q
      let f := fun v : ℕ => (v:ℤ)-x
      have r := width (S:=V) (A:=16*2^(H-k)+2) (f:=f) rad
        (fun v t => Nat.modEq_iff_dvd.mp (show Nat.ModEq (radix n) x v from z x s v t))
        (fun v t w m => by
          unfold f;rw [sub_sub_sub_cancel_right];push_cast;exact e v t w m H (u v t w m))
      rwa [card_image_of_injOn (show Set.InjOn f V by intro x _ y _ g;unfold f at g;omega)] at r
    simp [not_nonempty_iff_eq_empty.mp q]
  | @step V H h b f r _ ih =>
    have q : (V.image f).card≤fee n H h := by
      apply width rad
      · intro v t
        obtain ⟨T,g,_⟩ := r v t v t
        rw [← g];exact residue (d v t) _ _
      intro v t w m
      obtain ⟨T,g,s⟩ := r v t w m
      rw [← g,← s];push_cast
      exact jump a (d v t) (d w m) T (u v t w m)
    have J : V=(V.image f).biUnion fun y => V.filter fun v => f v=y := by
      ext v; simp only [mem_biUnion,mem_filter]
      exact ⟨fun t => ⟨_,mem_image_of_mem _ t,t,rfl⟩,fun ⟨_,_,t,_⟩ => t⟩
    conv_lhs => rw [J]
    apply card_biUnion_le.trans
    apply le_trans _ (Nat.mul_le_mul_right b q)
    rw [← smul_eq_mul,← sum_const]
    apply sum_le_sum
    intro y m
    apply ih y m (fun v t => d v (mem_filter.mp t).1) _
      (fun v t w s => e v (mem_filter.mp t).1 w (mem_filter.mp s).1)
      (fun v t w s => z v (mem_filter.mp t).1 w (mem_filter.mp s).1)
    intro v t w s
    obtain ⟨p,l⟩ := mem_filter.mp t
    obtain ⟨o,g⟩ := mem_filter.mp s
    obtain ⟨T,c,j⟩ := r v p w o
    exact tighten a (d v p) (d w o) T (c.trans (l.trans (g.symm.trans j.symm)))
#print axioms cost
end
end IslandPortRatioLevels
