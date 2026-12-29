import ShellTarget
import ShellInput
import PeriodPropagation

/-! First arrival at a specified terminal is sufficient. Nothing is
assumed about the terminal's orbit after the arrival. -/
namespace ShellTargetFirst
open Finset Q1Retention RecordEncode PeriodPropagation NearShare ShellInput
variable {L n y u b : ℕ} {B : Finset ℕ}

def first (y b n : ℕ) := S^[n] b=y ∧ ∀ i<n, S^[i] b≠y

theorem unique {m : ℕ} (p : first y b n) (q : first y b m) : n=m := by
  rcases lt_trichotomy n m with l|l|l
  · exact False.elim (q.2 _ l p.1)
  · exact l
  exact False.elim (p.2 _ l q.1)

theorem injective (p : first y b n) : Set.InjOn (fun i => S^[i] b) ↑(range (n+1)) := by
  have d {i j : ℕ} (v : i<j) (w : j≤n) (e : S^[i] b=S^[j] b) : False := by
    apply p.2 (n-j+i) (by omega)
    rw [Function.iterate_add_apply,e,←Function.iterate_add_apply,Nat.sub_add_cancel w,p.1]
  intro i hi j hj e
  rcases lt_trichotomy i j with l|l|l
  · exact False.elim (d l (Nat.le_of_lt_succ (mem_range.mp hj)) e)
  · exact l
  exact False.elim (d l (Nat.le_of_lt_succ (mem_range.mp hi)) e.symm)

theorem retain (o : b%2=1) (p : first y b n) : saved ≤ weight b n :=
  retained (by omega) n 0 ((injective p).mono
    (fun _ hv => range_mono (Nat.le_succ n) hv)) (fun _ _ => Nat.zero_le _)

theorem residual (p : first y b n) (L : ℕ) : first y (z L b n) (r L b n) := by
  have w := time L b n
  refine ⟨?_,?_⟩
  · rw [z,←Function.iterate_add_apply,Nat.add_comm,time,p.1]
  intro i hi
  rw [z,←Function.iterate_add_apply]
  exact p.2 _ (by omega)

theorem same {c : ℕ} (p : first y b n) (q : first y c n)
    (e : z L b n=z L c n) : t L b n = t L c n := by
  have w := residual p L
  rw [e] at w
  have a := unique w (residual q L)
  have b₁ := time L b n
  have c₁ := time L c n
  omega

theorem common (l : 0<L) (a : ∀ b ∈ B, b%2=1 ∧ first y b n)
    (e : u ∈ B.image (fun b => z L b n)) :
    (∑ b ∈ B.filter (fun b => z L b n = u), weight b n / b) ≤
      4 * NearMix.C * (L:ℝ)^3 * (1/(u:ℝ)) := by
  obtain ⟨c,hc,rfl⟩ := mem_image.mp e
  let m := t L c n
  let A := B.filter (fun b => z L b n = z L c n)
  have q (b) (hb : b ∈ A) : t L b n = m :=
    same (a b (mem_filter.mp hb).1).2 (a c hc).2 (mem_filter.mp hb).2
  have g (b) (hb : b ∈ A) : b%2=1 ∧ S^[m] b=z L c n ∧ NearGap.decay L (word b m) := by
    rw [←q b hb]
    obtain ⟨p,v⟩ := mem_filter.mp hb
    exact ⟨(a b p).1,v,(Classical.choose_spec (NearSplit.split L b n)).2.1⟩
  rw [mul_one_div]
  apply le_trans _ (NearGap.actual l g)
  apply sum_le_sum
  intro b hb
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply RecordShare.monotone (g b hb).1
  rw [←q b hb]
  exact (Classical.choose_spec (NearSplit.split L b n)).1

theorem share (l : 0<L) (a : ∀ b ∈ B, b%2=1 ∧ first y b n) :
    (∑ b ∈ B, weight b n / b) ≤
      4 * NearMix.C * (L:ℝ)^3 * ∑ u ∈ B.image (fun b => z L b n), 1/(u:ℝ) := by
  rw [←sum_fiberwise_of_maps_to (g:=fun b => z L b n)
    (t:=B.image (fun b => z L b n)) (fun b hb => mem_image_of_mem _ hb),mul_sum]
  exact sum_le_sum (fun _ e => common l a e)

#print axioms injective
#print axioms retain
#print axioms share

theorem single (l : 64≤L)
    (q : ∀ b ∈ B, b%2=1 ∧ S^[n] b=y ∧ (∀ i<n, S^[i] b ≠ y) ∧ ∀ i≤n, 2^L ≤ S^[i] b) :
    saved*(∑ b ∈ B, (1:ℝ)/b) ≤ cost L := by
  have a (b) (hb : b ∈ B) : b%2=1 ∧ first y b n :=
    ⟨(q b hb).1,(q b hb).2.1,(q b hb).2.2.1⟩
  apply le_trans (b:=∑ b ∈ B, weight b n / (b:ℝ))
  · rw [mul_sum]
    apply sum_le_sum
    intro b hb
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right (retain (a b hb).1 (a b hb).2) (by positivity)
  apply (share (by omega : 0<L) a).trans
  unfold cost
  have c := NearMix.base_pos.trans_le NearMix.le_C
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply ShellTarget.large (y:=y) l
  · intro u hu
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hu
    have o := (a b hb).1
    exact ⟨PeriodSpine.oddIter (by omega) o _,r L b n,
      (Classical.choose_spec (NearSplit.split L b n)).2.2,(residual (a b hb).2 L).1⟩
  intro u hu
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hu
  exact (q b hb).2.2.2 _ (Classical.choose_spec (NearSplit.split L b n)).1

theorem total (l : 64≤L)
    (q : ∀ b ∈ B, b%2=1 ∧ (∀ i<n, S^[i] b ≠ S^[n] b) ∧ ∀ i≤n, 2^L ≤ S^[i] b) :
    saved*(∑ b ∈ B, (1:ℝ)/b) ≤ (B.image (S^[n])).card * cost L := by
  rw [←sum_fiberwise_of_maps_to (g:=S^[n]) (t:=B.image (S^[n])) (fun b hb =>
    mem_image_of_mem _ hb),mul_sum,←nsmul_eq_mul,←sum_const]
  apply sum_le_sum
  intro y _
  apply single (n:=n) (y:=y) l
  intro b hb
  obtain ⟨m,e⟩ := mem_filter.mp hb
  exact ⟨(q b m).1,e,by rw [←e];exact (q b m).2⟩

#print axioms single
#print axioms total
end ShellTargetFirst
