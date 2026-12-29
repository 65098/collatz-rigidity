import RecordDyadic
import RecordShare
import RecordPair
import RecordTree

/-! Charge each path at the pair consisting of its cut and the
remaining number of odd steps. This is valid on periodic orbits too. -/
namespace RecordWindow
open Finset Q1Retention PeriodSpine PeriodMoment RecordShare
noncomputable section

def D (n M : ℕ) := (((range M).filter fun z => z%2=1) ×ˢ range (n+1)).image
  (fun p => S^[p.2] p.1)

theorem mem {n M y : ℕ} : y ∈ D n M ↔ ∃ z < M, z%2=1 ∧ ∃ j ≤ n, S^[j] z=y := by
  simp [D]
  exact ⟨fun ⟨z,j,⟨⟨l,o⟩,t⟩,e⟩ => ⟨z,l,o,j,t,e⟩,
    fun ⟨z,l,o,j,t,e⟩ => ⟨z,j,⟨⟨l,o⟩,t⟩,e⟩⟩

theorem card (n M : ℕ) : (D n M).card ≤ M*(n+1) := by
  apply card_image_le.trans
  rw [card_product,card_range]
  exact Nat.mul_le_mul_right _ ((card_filter_le ..).trans (card_range M).le)

def fee (K : ℕ) := RecordBound.C * 2000 * (999/1000:ℝ)^K

theorem fee_pos (K : ℕ) : 0 < fee K := by
  have := RecordBound.base_pos.trans_le RecordBound.le_C
  unfold fee
  positivity

def pair (n b : ℕ) := (z b n,r b n)

variable {n M K : ℕ} {A B : Finset ℕ}

theorem charge (p : ∀ b ∈ B, b%2=1) (n : ℕ) :
    (∑ b ∈ B, weight b n / b) ≤ RecordBound.C * (∑ e ∈ B.image (pair n), 1/(e.1:ℝ)) := by
  rw [←sum_fiberwise_of_maps_to (g:=pair n) (t:=B.image (pair n))
    (fun b hb => mem_image_of_mem _ hb),mul_sum]
  apply sum_le_sum
  intro e _
  let U := B.filter (fun b => pair n b = e)
  have s : ∀ b ∈ U, b%2=1 ∧ S^[n-e.2] b=e.1 ∧ UnitWord.slow 0 (RecordEncode.word b (n-e.2)) := by
    intro b hb
    obtain ⟨u,v⟩ := mem_filter.mp hb
    rw [←v]
    change _ ∧ S^[n-r b n] b = z b n ∧ UnitWord.slow 0 (RecordEncode.word b (n-r b n))
    rw [show n-r b n=t b n by have := time b n; omega]
    exact ⟨p b u,rfl,(pieces b n).2⟩
  apply le_trans _ (slice s)
  exact sum_le_sum (fun b hb =>
    div_le_div_of_nonneg_right (RecordShare.monotone (s b hb).1 (Nat.sub_le ..)) (by positivity))

theorem paths (p : ∀ b ∈ B, b%2=1 ∧ S^[n] b ∈ A) (d : Disjoint A (D n M))
    (l : 2^(2*K) ≤ M) :
    (∑ b ∈ B, weight b n / b) ≤ fee K * ((n:ℝ)+1+A.card) := by
  let P := B.image (pair n)
  have u : ∀ e ∈ P, e.1%2=1 ∧ e.2 ≤ n ∧ RecordSplit.fast (RecordEncode.word e.1 e.2) ∧
      S^[e.2] e.1 ∈ A := by
    intro e he
    obtain ⟨b,hb,rfl⟩ := mem_image.mp he
    obtain ⟨o,a⟩ := p b hb
    change (z b n)%2=1 ∧ r b n ≤ n ∧ _ ∧ S^[r b n] (z b n) ∈ A
    refine ⟨oddIter (by omega) o _,by have := time b n; omega,(pieces _ _).1,?_⟩
    rw [z,← Function.iterate_add_apply,Nat.add_comm,time]
    exact a
  have m : ∀ e ∈ P, 2^(2*K) ≤ e.1 := by
    intro e he
    obtain ⟨o,t,_,a⟩ := u e he
    exact l.trans (le_of_not_gt (fun r => disjoint_left.mp d a
      (mem.mpr ⟨e.1,r,o,e.2,t,rfl⟩)))
  have v := RecordDyadic.sum (A:=P) Prod.fst (by norm_num : (0:ℝ) ≤ 999/1000)
    (by norm_num) (by decide : 0<2) (by positivity : (0:ℝ) ≤ n+1+A.card) m (by
      intro L Q q g
      exact RecordPair.mass_aux (by omega) g (fun e he => u e (q he)))
  apply (charge (fun b hb => (p b hb).1) n).trans
  apply (mul_le_mul_of_nonneg_left v (RecordBound.base_pos.le.trans RecordBound.le_C)).trans
  unfold fee
  norm_num
  exact le_of_eq (by ring)

theorem bound (o : ∀ y ∈ A, y%2=1) (d : Disjoint A (D n M)) (l : 2^(2*K) ≤ M) :
    (∑ y ∈ A, v n y) ≤ fee K * ((n:ℝ)+1+A.card) :=
  RecordTree.bound o (fun _ p => paths p d l)

#print axioms paths
#print axioms bound
end
end RecordWindow

