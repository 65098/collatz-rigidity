import FloorCanonical
import FloorAtomTail

/-! The finite orbit minimum is on the source trajectory. Therefore a
single canonical-label exception controls all pairs simultaneously. -/
namespace FloorJointAtom
open Finset Q3ShellCount FloorMeet FloorCanonical FloorAtomTail Filter Topology
variable {x h b y : ℕ}

def joint (h b y : ℕ) := (box h).filter fun x =>
  FloorCanonical.label h x=b ∧ FloorAtom.label h x=y

def positive (b y : ℕ) : Prop := ∃ c K : ℕ, ∀ h ≥ K, 2^h ≤ c*(joint h b y).card

theorem consistent (a : x ∈ box h) (v : x ∉ exceptional h) :
    FloorCanonical.label h x = least (FloorAtom.label h x) := by
  have p := (Nat.two_pow_pos _).trans_le (mem_Ico.mp a).1
  obtain ⟨i,e⟩ := FloorAtomAll.attained (x:=x) (h:=h) rfl
  have q := (GateTest.pos x i p).trans_eq e
  exact (FloorCanonical.exact a v).trans ((eq_iff p q).mpr ⟨i,0,e⟩)

theorem subset (h b y : ℕ) : joint h b y ⊆ FloorAtom.atom h y := by
  intro x hx
  obtain ⟨m,_,v⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨m,v⟩

theorem recover (h y : ℕ) :
    FloorAtom.atom h y ⊆ joint h (least y) y ∪ exceptional h := by
  intro x hx
  obtain ⟨m,e⟩ := mem_filter.mp hx
  by_cases w : x ∈ exceptional h
  · exact mem_union.mpr (.inr w)
  exact mem_union.mpr (.inl (mem_filter.mpr ⟨m,by rw [consistent m w,e],e⟩))

theorem wrong (e : least y ≠ b) (h : ℕ) : joint h b y ⊆ exceptional h := by
  intro x hx
  obtain ⟨m,q,t⟩ := mem_filter.mp hx
  by_contra v
  exact e (by rw [←t,←consistent m v,q])

theorem criterion : positive b y ↔ good y ∧ least y=b := by
  constructor
  · rintro ⟨c,K,w⟩
    refine ⟨(FloorAtomAll.classify y).mp ⟨c,K,fun h a =>
      (w h a).trans (Nat.mul_le_mul_left _ (card_le_card (subset h b y)))⟩,?_⟩
    by_contra e
    obtain ⟨h,t,r⟩ := ((eventually_ge_atTop K).and (FloorMeet.small c)).exists
    exact r.not_ge ((w h t).trans (Nat.mul_le_mul_left _ (card_le_card (wrong e h))))
  rintro ⟨g,rfl⟩
  obtain ⟨c,K,w⟩ := (FloorAtomAll.classify y).mpr g
  obtain ⟨J,d⟩ := eventually_atTop.mp (FloorMeet.small (2*c))
  refine ⟨2*c,K+J,?_⟩
  intro h a
  have u := (w h (by omega)).trans
    (Nat.mul_le_mul_left c ((card_le_card (recover h y)).trans (card_union_le ..)))
  have f := d h (by omega)
  rw [Nat.mul_add] at u
  rw [Nat.mul_assoc] at f ⊢
  omega

theorem uniform {ε : ℝ} (p : 0<ε) :
    ∀ᶠ h : ℕ in atTop, ∀ y : ℕ,
      ((FloorAtom.atom h y).card:ℝ)/2^h - (joint h (least y) y).card/(2:ℝ)^h < ε := by
  filter_upwards [FloorMeet.null.eventually (gt_mem_nhds p)] with h a
  intro y
  apply lt_of_le_of_lt _ a
  rw [←sub_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [sub_le_iff_le_add']
  exact_mod_cast (card_le_card (recover h y)).trans (card_union_le ..)

#print axioms consistent
#print axioms criterion
#print axioms uniform
end FloorJointAtom
