import RecordCandidate
import RecordShell

/-! A cut point may recur at several clocks. Keep the odd clock as part
of the key. On a short segment its value is reconstructed from the full
shortcut clock, so there is no factor n in the short-segment count. -/
namespace RecordPair
open Finset Q3ShellCount Q1Retention CrossScale Clock24 RecordEncode RecordSplit
noncomputable section
variable {P : Finset (ℕ × ℕ)} {A : Finset ℕ} {n L h t : ℕ}

def clock (p : ℕ × ℕ) := (word p.1 p.2).sum

theorem recover {p : ℕ × ℕ} (o : p.1%2=1) (e : clock p = t) :
    run p.1 t = S^[p.2] p.1 ∧ odds p.1 t = p.2 := by
  obtain ⟨r,s,_⟩ := Competition.WordClock.pathClock (path o p.2)
  rw [←e,clock]
  rw [List.sum_reverse] at r s
  rw [List.length_reverse,RecordEncode.length] at s
  exact ⟨r,s⟩

theorem fixed (a : ∀ p ∈ P, p.1%2=1 ∧ S^[p.2] p.1 ∈ A ∧ clock p = t) :
    P.card ≤ 2^t*A.card := by
  have u : Set.InjOn Prod.fst (P : Set (ℕ × ℕ)) := by
    intro p hp q hq d
    have r := (recover (a p hp).1 (a p hp).2.2).2
    rw [d,(recover (a q hq).1 (a q hq).2.2).2] at r
    exact Prod.ext d r.symm
  rw [←card_image_iff.mpr u]
  apply (RecordEarly.fibres _ t).trans
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro y hy
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
  rw [(recover (a p hp).1 (a p hp).2.2).1]
  exact (a p hp).2.1

theorem short (a : ∀ p ∈ P, p.1%2=1 ∧ S^[p.2] p.1 ∈ A ∧ clock p < h) :
    P.card ≤ 2^h*A.card := by
  have l : Set.MapsTo clock P (range h) := fun p hp => mem_range.mpr (a p hp).2.2
  rw [card_eq_sum_card_fiberwise l]
  refine le_trans (b:=∑ t ∈ range h, 2^t*A.card) ?_ ?_
  · apply sum_le_sum
    intro t _
    apply fixed
    intro p hp
    obtain ⟨u,e⟩ := mem_filter.mp hp
    exact ⟨(a p u).1,(a p u).2.1,e⟩
  rw [←sum_mul,Nat.geomSum_eq (by decide : 2 ≤ 2)]
  exact Nat.mul_le_mul_right _ (by simp)

theorem long (l : h ≤ L) (b : ∀ p ∈ P, p.1 ∈ box L)
    (a : ∀ p ∈ P, p.1%2=1 ∧ p.2 ≤ n ∧ fast (word p.1 p.2) ∧ h ≤ clock p) :
    (P.card : ℝ) ≤ ((n:ℝ)+1) * (2^L * (999/1000:ℝ)^h) := by
  have u : P ⊆ P.image Prod.fst ×ˢ range (n+1) :=
    fun p hp => mem_product.mpr ⟨mem_image_of_mem _ hp,
      mem_range.mpr (Nat.lt_succ_of_le (a p hp).2.1)⟩
  have v : P.image Prod.fst ⊆ box L := by
    intro z hz
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
    exact b p hp
  have e := RecordShell.long l v (by
    intro z hz
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
    obtain ⟨o,_,f,t⟩ := a p hp
    exact RecordCandidate.long o f t)
  have t := card_le_card u
  rw [card_product,card_range,mul_comm] at t
  apply le_trans _ (mul_le_mul_of_nonneg_left e (by positivity : (0:ℝ) ≤ n+1))
  exact_mod_cast t

theorem count (l : h+h ≤ L) (b : ∀ p ∈ P, p.1 ∈ box L)
    (a : ∀ p ∈ P, p.1%2=1 ∧ p.2 ≤ n ∧ fast (word p.1 p.2) ∧ S^[p.2] p.1 ∈ A) :
    (P.card : ℝ) ≤ ((n:ℝ)+1+A.card) * (2^L * (999/1000:ℝ)^h) := by
  let B := P.filter fun p => h ≤ clock p
  have s : B ⊆ P := filter_subset _ _
  have u := long (n:=n) (show h ≤ L by omega) (fun p hp => b p (s hp)) (by
    intro p hp
    obtain ⟨o,t,f,_⟩ := a p (s hp)
    exact ⟨o,t,f,(mem_filter.mp hp).2⟩)
  have t : ((P \ B).card : ℝ) ≤ A.card * (2:ℝ)^h := by
    rw [mul_comm]
    norm_cast
    apply short
    intro p hp
    obtain ⟨v,d⟩ := mem_sdiff.mp hp
    exact ⟨(a p v).1,(a p v).2.2.2,lt_of_not_ge fun m => d (mem_filter.mpr ⟨v,m⟩)⟩
  have v : (2:ℝ)^h ≤ 2^L * (999/1000:ℝ)^h := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ) ≤ 999/1000) _)
      (by positivity))
    rw [div_pow,one_pow,←mul_div_assoc,mul_one,le_div_iff₀ (by positivity),←pow_add]
    exact pow_le_pow_right₀ (by norm_num) l
  have e : (B.card:ℝ) + (P \ B).card = P.card := by
    rw [add_comm]
    exact_mod_cast card_sdiff_add_card_eq_card s
  rw [←e,add_mul]
  exact add_le_add u (t.trans (mul_le_mul_of_nonneg_left v (by positivity)))

theorem mass_aux (l : h+h ≤ L) (b : ∀ p ∈ P, p.1 ∈ box L)
    (a : ∀ p ∈ P, p.1%2=1 ∧ p.2 ≤ n ∧ fast (word p.1 p.2) ∧ S^[p.2] p.1 ∈ A) :
    (∑ p ∈ P, (1:ℝ)/p.1) ≤ ((n:ℝ)+1+A.card)*(999/1000:ℝ)^h := by
  calc
    _ ≤ ∑ _p ∈ P, (1:ℝ)/2^L := by
      apply sum_le_sum
      intro p hp
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (mem_Ico.mp (b p hp)).1)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,←mul_div_assoc,mul_one,div_le_iff₀ (by positivity)]
      exact (count l b a).trans_eq (by ring)

theorem mass (b : ∀ p ∈ P, p.1 ∈ box L)
    (a : ∀ p ∈ P, p.1%2=1 ∧ p.2 ≤ n ∧ fast (word p.1 p.2) ∧ S^[p.2] p.1 ∈ A) :
    (∑ p ∈ P, (1:ℝ)/p.1) ≤ ((n:ℝ)+1+A.card)*(999/1000:ℝ)^(L/100) :=
  mass_aux (by omega) b a

#print axioms short
#print axioms long
#print axioms mass_aux
#print axioms mass
end
end RecordPair
