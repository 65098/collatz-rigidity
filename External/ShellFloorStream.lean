import ShellFloorBand
import RecordTree

/-! Transport a finite family of forward minima to earlier sources and
pay for at most one first-arrival clock per odd step. -/
namespace ShellFloorStream
open Finset CrossScale Clock24 PeriodPropagation Q1Retention PeriodMoment ShellInput
variable {A : Finset ℕ} {h j k b : ℕ}

theorem first (o : b%2=1) (u : 2^(k+j) ≤ S^[j] b)
    (p : ∀ i, S^[j] b ≤ run (S^[j] b) i) :
    ∃ t, MinArrival.first b t ∧ 2^k ≤ run b t ∧ odds b t ≤ j := by
  classical
  let t := Nat.find (TimedMinimum.attain b)
  have m : MinArrival.first b t := by
    have a : ∀ i, run b t ≤ run b i := Nat.find_spec (TimedMinimum.attain b)
    refine ⟨a,?_⟩
    intro i hi
    exact lt_of_not_ge fun e =>
      hi.not_ge (Nat.find_min' (TimedMinimum.attain b) (fun r => e.trans (a r)))
  obtain ⟨d,r,e,_⟩ := Q3ShellOdd.lift b o j
  have q : t ≤ d := by
    by_contra! a
    have w := p (t-d)
    rw [←e,←shifted,Nat.add_sub_of_le a.le] at w
    exact (m.2 d a).not_ge w
  have v : odds b t ≤ j := by
    obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le q
    rw [ChargeLanding.splitOdds] at r
    omega
  refine ⟨t,m,?_,v⟩
  have a := (ShellFloorLift.first o m).1
  have s := PeriodSpine.height (S^[odds b t] b) (j-odds b t)
  rw [←Function.iterate_add_apply,Nat.sub_add_cancel v,a] at s
  rw [Nat.add_comm,pow_add] at u
  exact le_of_mul_le_mul_left (u.trans (s.trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))))) (Nat.two_pow_pos j)

theorem bound (l : 64 ≤ k) (d : k+j ≤ h)
    (q : ∀ y ∈ A, y%2=1 ∧ 2^h ≤ y ∧ ∀ i, y ≤ run y i) :
    (∑ y ∈ A, v j y) ≤ ((j:ℝ)+1)*cost k/saved := by
  apply RecordTree.bound (fun y hy => (q y hy).1)
  intro B w
  have a (b : ℕ) (hb : b ∈ B) :
      ∃ t, MinArrival.first b t ∧ 2^k ≤ run b t ∧ odds b t ≤ j := by
    obtain ⟨o,e⟩ := w b hb
    obtain ⟨_,u,p⟩ := q _ e
    exact first o ((Nat.pow_le_pow_right (by decide) d).trans u) p
  choose! t f u r using a
  have s := ShellFloorBand.clocks (B:=B) (j:=t) l (fun b hb => ⟨(w b hb).1,f b hb,u b hb⟩)
  have c : (B.image (fun b => odds b (t b))).card ≤ j+1 := by
    apply le_trans _ (card_range _).le
    apply card_le_card
    intro n hn
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hn
    exact mem_range.mpr (Nat.lt_succ_of_le (r b hb))
  rw [le_div_iff₀ saved_pos,mul_comm]
  apply le_trans _ (s.trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast c : ((B.image (fun b => odds b (t b))).card:ℝ) ≤ (j:ℝ)+1)
    (ShellFloorBand.nonneg _)))
  apply mul_le_mul_of_nonneg_left _ saved_pos.le
  apply sum_le_sum
  intro b hb
  apply div_le_div_of_nonneg_right _ (by positivity)
  simpa [weight] using RecordShare.monotone (w b hb).1 (Nat.zero_le j)

theorem shell (l : 64 ≤ h-(h/4+2))
    (q : ∀ y ∈ A, y%2=1 ∧ y ∈ Q3ShellCount.box h ∧ ∀ i, y ≤ run y i) :
    (∑ y ∈ A, StreamEdge.mass y) ≤
      (((h/4+2:ℕ):ℝ)+1)*cost (h-(h/4+2))/saved := by
  have e : ∑ y ∈ A, StreamEdge.mass y = ∑ y ∈ A, v (h/4+2) y := by
    apply sum_congr rfl
    intro y hy
    have r : y.log2=h := StreamClock.logarithm (q y hy).2.1
    rw [StreamEdge.mass,StreamEdge.depth,StreamEdge.band,r,v]
  rw [e]
  apply bound (h:=h) l (by omega)
  intro y hy
  obtain ⟨o,b,p⟩ := q y hy
  exact ⟨o,(mem_Ico.mp b).1,p⟩

#print axioms first
#print axioms bound
#print axioms shell
end ShellFloorStream
