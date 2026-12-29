-- Lean 4.30.0-rc2, imports the external bridge.
import IslandPortRatioHalve
import IslandPortRatioMulti
namespace IslandPortRatioPairPack
open IslandPortRatioHalve
open IslandPortRatioRelay IslandPortRatioChain IslandPortRatioLevels
open GuardDualTable GuardLinkFan GuardLinkSuffix GuardLinkTotal
open ForestPivotPacking StripTriStamp StripTriGraph Finset Classical
noncomputable section
variable {n : ℕ} {F : Data n} {j r k : Fin (n+1)} {L R V : Finset ℕ} {z y b : ℕ}
variable {P : ℕ → Port n} {i : ℕ → ℕ}
theorem restrict {U : Finset ℕ} {K H : ℕ} (t : Route P U K H b) (m : V⊆U) : Route P V K H b := by
  induction t with
  | stop => exact .stop
  | pay _ ih => exact .pay ih
  | skip h f _ ih => exact .skip h (fun v p w q => f v (m p) w (m q)) ih

theorem bound (a : 2^128≤n) (l : F.h k<F.h r)
    (g : ∀ v∈V, Chosen F j r k L R z v (P v))
    (u : ∀ v∈V, i v∈(P v).S ∧ low (P v) (i v)=y)
    {U : Finset ℕ} (m0 : V⊆U) (t : Route P U (F.h k) (F.h r) b) : V.card*2^b≤2^(F.h r-F.h k) := by
  have d : ∀ v∈V, Valid (P v) (i v) :=
    fun v m => ⟨(g v m).1.1.1.1,(g v m).2.1,(u v m).1⟩
  have r : Route P V (F.h k) (F.h r) b := restrict t m0
  apply pack a r d _ V (Subset.refl _)
  · intro v m w o
    have G := g v m
    have J := g w o
    have h := upstream (by omega) l G J (u v m).1 (u w o).1 ((u v m).2.trans (u w o).2.symm)
    obtain ⟨A,_,M,_,C,_⟩ := G.2.2.1
    obtain ⟨B,_,N,_,D,_⟩ := J.2.2.1
    have e : mid (P v) (P v).i=mid (P w) (P w).i := (determine (by omega) A B (M.trans N.symm)
      (congrArg (fun s : Code => s.1.2.1) (C.trans D.symm)) (congrArg Prod.snd (C.trans D.symm))).1
    apply tighten a (d v m) (d w o) (middle G J)
    change (mid (P v) (i v):ℤ)-mid (P v) (P v).i=(mid (P w) (i w):ℤ)-mid (P w) (P w).i
    rw [h,e]
  · intro v m w o q
    have s := jump a (d v m) (d w o) (bottom (g v m) (g w o)) q
    change |((low (P v) (i v):ℤ)-((P v).D (P v).i).v (P v).c)-
      ((low (P w) (i w):ℤ)-((P w).D (P w).i).v (P w).c)|≤_ at s
    rw [(g v m).2.2.2.2.1,(g w o).2.2.2.2.1,(u v m).2,(u w o).2,
      show ((y:ℤ)-v)-(y-w)=-(v-w:ℤ) by ring,abs_neg] at s
    rw [Nat.sub_self,pow_zero] at s
    have c : v%radix n=w%radix n := by
      rw [← (g v m).2.2.2.2.1,← (g w o).2.2.2.2.1]
      exact congrArg (fun c : Code => c.1.2.2.2.2.2)
        ((g v m).2.2.1.2.2.2.2.1.trans (g w o).2.2.1.2.2.2.2.1.symm)

    have p : 18<radix n := by
      unfold radix StripGateClock.gap
      have e : 2^2≤6*(n+2)^6 := by
        have q : 0<(n+2)^6 := by positivity
        omega
      have h := (Nat.le_log2 (by omega : 6*(n+2)^6≠0)).mpr e
      exact lt_of_lt_of_le (by decide : 18<2^5) (Nat.pow_le_pow_right (by decide) (by omega))
    have E := Nat.mod_add_div v (radix n)
    have J := Nat.mod_add_div w (radix n)
    rw [abs_le] at s
    rcases lt_trichotomy (v/radix n) (w/radix n) with x|x|x
    · have z0 := Nat.mul_le_mul_left (radix n) (Nat.succ_le_of_lt x)
      rw [Nat.mul_succ] at z0;omega
    · rw [x] at E;omega
    have z0 := Nat.mul_le_mul_left (radix n) (Nat.succ_le_of_lt x)
    rw [Nat.mul_succ] at z0;omega

theorem volume (a : 2^128≤n) (l : F.h k<F.h r)
    (g : ∀ v∈V, Chosen F j r k L R z v (P v))
    (s : Route P V (F.h k) (F.h r) G) :
    V.card*N n*2^G ≤ (V.biUnion fun v => lows (P v)).card*2^(F.h r-F.h k) := by
  let b := 2^(F.h r-F.h k)/2^G
  let U := V.biUnion fun v => lows (P v)
  let T := fun y => V.filter fun v => y∈lows (P v)
  have B : ∀ y, (T y).card≤b := by
    intro y
    have q : ∀ v∈T y, ∃ x∈(P v).S, low (P v) x=y :=
      fun v t => mem_image.mp (mem_filter.mp t).2
    choose! i t e using q
    apply (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr
    exact bound a l (fun v m => g v (mem_filter.mp m).1)
      (fun v m => ⟨t v m,e v m⟩) (filter_subset _ _) s
  have m : V.card*N n≤U.card*b := by
    calc
      V.card*N n ≤ ∑ v∈V, (lows (P v)).card := by
        rw [← smul_eq_mul,← sum_const]
        apply sum_le_sum
        intro v t
        have h := g v t
        have d := (ForestCoreSync.matching h.1.1.1.1.1.1.1.1 (P v).c (P v).c).2
        unfold lows low
        rw [card_image_of_injOn d]
        exact h.1.1.1.2.2
      _ = ∑ v∈V, ∑ y∈U, if y∈lows (P v) then 1 else (0:ℕ) := by
        apply sum_congr rfl
        intro v t
        have e : U.filter (fun y => y∈lows (P v))=lows (P v) := by
          ext y
          exact ⟨fun r => (mem_filter.mp r).2,fun r => mem_filter.mpr ⟨mem_biUnion.mpr ⟨v,t,r⟩,r⟩⟩
        rw [← sum_filter,e];simp
      _ = ∑ y∈U, (T y).card := by
        rw [sum_comm]
        apply sum_congr rfl
        intro y _
        rw [← sum_filter];simp [T]
      _ ≤ U.card*b := by
        rw [← smul_eq_mul,← sum_const]
        exact sum_le_sum (fun y _ => B y)
  exact (Nat.mul_le_mul_right _ m).trans (by rw [mul_assoc];exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _))
#print axioms volume
end
end IslandPortRatioPairPack
