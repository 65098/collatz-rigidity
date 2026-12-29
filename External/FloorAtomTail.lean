import FloorAtomAll
import FloorMeet

/-! A common exceptional set, independent of the list of minimum labels.
Multiples of three in a bounded range cost only linearly in its width,
by charging the odd part of the starting point. -/
namespace FloorAtomTail
open Finset Filter Topology Classical CrossScale Clock24 Q3ShellCount FloorClock FloorAtom
noncomputable section
variable {x y h : ℕ}

def minimum (x : ℕ) := run x (Classical.choose (TimedMinimum.attain x))
def good (y : ℕ) := y%2=1 ∧ y%3≠0 ∧ ∀ i, y≤run y i
def error (h : ℕ) :=
  (box h).filter fun x => label h x ≠ minimum x ∨ ¬ good (label h x)

theorem min_le (x j : ℕ) : minimum x ≤ run x j :=
  Classical.choose_spec (TimedMinimum.attain x) j

theorem exact (x h : ℕ) : label h x = minimum x ↔ TimedMinimum.settled x (limit h) := by
  constructor
  · intro e
    obtain ⟨i,l,p⟩ := exists_mem_eq_inf'
      (show (range (limit h+1)).Nonempty by simp) (run x)
    change label h x=run x i at p
    exact ⟨i,Nat.le_of_lt_succ (mem_range.mp l),fun j =>
      p.ge.trans (e.le.trans (min_le _ _))⟩
  rintro ⟨i,l,v⟩
  apply le_antisymm
  · exact (inf'_le (run x) (mem_range.mpr (Nat.lt_succ_of_le l))).trans (v _)
  exact le_inf' _ _ (fun j _ => min_le _ _)

theorem disagreement (h : ℕ) :
    (box h).filter (fun x => label h x ≠ minimum x) = TimedMinimum.unresolved (2^h) := by
  ext x
  simp only [mem_filter,box,pow_succ',TimedMinimum.unresolved,clock,ne_eq,exact]

theorem permanent (x i : ℕ) : minimum x ≤ run (minimum x) i := by
  unfold minimum
  rw [←shifted]
  exact min_le _ _

theorem unit (u : minimum x%3≠0) : good (minimum x) := by
  have t : minimum x ≤ T (minimum x) := permanent x 1
  unfold T at t
  exact ⟨by split at t <;> omega,u,permanent x⟩

theorem paid (h B : ℕ) :
    (error h).card ≤ (TimedMinimum.unresolved (2^h)).card + (FloorMeet.high h B).card + (B+1) := by
  have sub : error h ⊆ TimedMinimum.unresolved (2^h) ∪ FloorMeet.high h B ∪ small h (B+1) := by
    intro x hx
    obtain ⟨m,r⟩ := mem_filter.mp hx
    by_cases e : label h x = minimum x
    · have d : minimum x%3=0 := by
        by_contra t
        exact (r.resolve_left (not_not.mpr e)) (e.symm ▸ unit t)
      by_cases l : B < FloorMeet.low h x
      · exact mem_union.mpr (.inl (mem_union.mpr (.inr (mem_filter.mpr ⟨m,l⟩))))
      have q : Q1Retention.oddPart x ≤ minimum x := FloorAtom.exceptional d
      have v := FloorMeet.label_le h x
      exact mem_union.mpr (.inr (mem_filter.mpr ⟨m,by omega⟩))
    rw [←disagreement]
    exact mem_union.mpr (.inl (mem_union.mpr (.inl (mem_filter.mpr ⟨m,e⟩))))
  exact (card_le_card sub).trans ((card_union_le ..).trans
    (Nat.add_le_add (card_union_le ..) (small_card ..)))

theorem smallError (c : ℕ) : ∀ᶠ h : ℕ in atTop, c*(error h).card < 2^h := by
  obtain ⟨B,_,g⟩ := FloorMeet.tight (3*c)
  obtain ⟨K,r⟩ := eventually_atTop.mp (TimedMinimum.small (3*c))
  filter_upwards [g,eventually_ge_atTop (K+3*c*(B+1))] with h p l
  have v := Nat.lt_two_pow_self (n:=h)
  have m := p B le_rfl
  have t := r _ (by omega : K≤2^h)
  have q := Nat.mul_le_mul_left c (paid h B)
  rw [mul_add,mul_add] at q
  rw [Nat.mul_assoc] at t m
  rw [Nat.mul_assoc 3 c] at l
  omega

theorem null : Tendsto (fun h => ((error h).card:ℝ)/2^h) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε p
  obtain ⟨c,q⟩ := exists_nat_gt (1/ε)
  filter_upwards [smallError c] with h l
  have u : 0<(c:ℝ) := lt_trans (by positivity) q
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)]
  apply lt_trans _ ((one_div_lt p u).mp q)
  rw [div_lt_div_iff₀ (by positivity) u,one_mul,mul_comm]
  exact_mod_cast l

theorem outside (m : x ∈ box h) (e : x ∉ error h) :
    label h x = minimum x ∧ good (minimum x) := by
  have q : ¬(label h x ≠ minimum x ∨ ¬good (label h x)) :=
    fun r => e (mem_filter.mpr ⟨m,r⟩)
  push Not at q
  exact ⟨q.1,q.1 ▸ q.2⟩

def observed (h : ℕ) (P : ℕ → Prop) := (box h).filter fun x => P (label h x)
def projected (h : ℕ) (P : ℕ → Prop) :=
  (box h).filter fun x => good (minimum x) ∧ P (minimum x)

theorem project (h : ℕ) (P : ℕ → Prop) :
    |((observed h P).card:ℝ)/2^h - (projected h P).card/(2:ℝ)^h| ≤
      (error h).card/(2:ℝ)^h := by
  have g : observed h P ⊆ projected h P ∪ error h := by
    intro x hx
    obtain ⟨m,t⟩ := mem_filter.mp hx
    by_cases e : x ∈ error h
    · exact mem_union.mpr (.inr e)
    obtain ⟨v,p⟩ := outside m e
    exact mem_union.mpr (.inl (mem_filter.mpr ⟨m,p,v ▸ t⟩))
  have r : projected h P ⊆ observed h P ∪ error h := by
    intro x hx
    obtain ⟨m,_,t⟩ := mem_filter.mp hx
    by_cases e : x ∈ error h
    · exact mem_union.mpr (.inr e)
    exact mem_union.mpr (.inl (mem_filter.mpr ⟨m,by rwa [(outside m e).1]⟩))
  rw [←sub_div,abs_div,abs_of_pos (by positivity : 0 < (2:ℝ)^h)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [abs_sub_le_iff,sub_le_iff_le_add',sub_le_iff_le_add']
  exact ⟨by exact_mod_cast (card_le_card g).trans (card_union_le ..),
    by exact_mod_cast (card_le_card r).trans (card_union_le ..)⟩

theorem uniform {ε : ℝ} (p : 0<ε) :
    ∀ᶠ h : ℕ in atTop, ∀ P : ℕ → Prop,
      |((observed h P).card:ℝ)/2^h - (projected h P).card/(2:ℝ)^h| < ε := by
  filter_upwards [null.eventually (gt_mem_nhds p)] with h u
  exact fun P => (project h P).trans_lt u

theorem mem_observed {P : ℕ → Prop} (hx : x ∈ observed h P) : x ∈ box h ∧ P (label h x) :=
  mem_filter.mp hx

theorem discard :
    Tendsto (fun h => ((observed h (fun y => ¬good y)).card:ℝ)/2^h) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds null
  · intro h; positivity
  intro h
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card
    (fun x hx => mem_filter.mpr ⟨(mem_observed hx).1,.inr (mem_observed hx).2⟩))) (by positivity)

#print axioms disagreement
#print axioms paid
#print axioms null
#print axioms uniform
#print axioms discard
end
end FloorAtomTail
