-- Lean 4.30.0-rc2. The first marked ancestors can be charged by 1 plus their actual clock gap.
import StripDeadline
namespace StripStopping
open ActiveWalk StripWidths StripRegular StripDeadline GuardRankNoise GuardSourceTower GuardBloomCost
open Classical Clock24 SummitTree
noncomputable section

def valSet (D : Budget) (i x : ℕ) : Set ℝ :=
  {y | ∃ s, front i x s ∧ y=1+height D s}
def fund (D : Budget) (i x : ℕ) := sInf (valSet D i x)
def fee (i x : ℕ) := 1+(StripWidths.gap i x:ℝ)

theorem existsState (i x : ℕ) : ∃ s, front i x s := by
  let a := arm x (i+1)
  let b := arm (x+1) (i+1)
  have p {u v : Arm} (q : u.p≤v.p) : ∃ s, Rep u v s := by
    refine ⟨(v.p-u.p,(v.x:ℤ)-3^(v.p-u.p)*(u.x:ℤ)),?_,?_⟩ <;> simp only <;> omega
  rcases le_total a.p b.p with q|q
  · obtain ⟨s,z⟩ := p q;exact ⟨s,.inl z⟩
  obtain ⟨s,z⟩ := p q;exact ⟨s,.inr z⟩

theorem available (D : Budget) (i x : ℕ) : (valSet D i x).Nonempty := by
  obtain ⟨s,a⟩ := existsState i x
  exact ⟨_,s,a,rfl⟩

theorem lb (D : Budget) (i x : ℕ) : fee i x ∈ lowerBounds (valSet D i x) := by
  rintro _ ⟨s,p,rfl⟩
  unfold fee StripWidths.gap height level
  rw [StripLaw.gap p];linarith [D.free s]

theorem enough (D : Budget) (i x : ℕ) : fee i x ≤ fund D i x :=
  le_csInf (available _ _ _) (lb _ _ _)

theorem pos (D : Budget) (i x : ℕ) : 0≤fund D i x :=
  le_trans (by unfold fee;positivity) (enough _ _ _)

theorem floor (D : Budget) {i x : ℕ} {s : S} (a : front i x s) :
    fund D i x ≤ 1+height D s :=
  csInf_le ⟨_,lb _ _ _⟩ (show _∈valSet D i x from ⟨s,a,rfl⟩)

theorem pair (D : Budget) (i x : ℕ) :
    fund D (i+1) x + fund D (i+1) (x+2^(i+1)) ≤ 2*fund D i x := by
  rw [← div_le_iff₀' (by norm_num : (0:ℝ)<2)]
  apply le_csInf (available _ _ _)
  rintro _ ⟨s,p,rfl⟩
  obtain ⟨u,v,a,b,k⟩ := stepPair _ _ _ p
  have f : front (i+1) x u := by
    have z := digit x (i+1) 0
    have y := digit (x+1) (i+1) 0
    rw [mul_zero,add_zero] at z y
    unfold front;rw [z,y];exact a
  have g : front (i+1) (x+2^(i+1)) v := by
    have z := digit x (i+1) 1
    have y := digit (x+1) (i+1) 1
    rw [mul_one] at z y
    unfold front;rw [Nat.add_right_comm x _ 1,z,y];exact b
  have e := stable D s;unfold mean at e
  have m := floor D f
  have n := floor D g
  rcases k with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> linarith

def free (A : ℕ → Finset ℕ) (i x : ℕ) := (visits A i x).card≤0
def left (D : Budget) (A : ℕ → Finset ℕ) (i x : ℕ) :=
  if free A i x then fund D i x else 0

theorem next {i x y : ℕ} {A : ℕ → Finset ℕ} (a : y%2^(i+1)=x)
    (p : free A (i+1) y) : free A i x ∧ x∉A i := by
  have z := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero p)
  constructor
  · apply le_of_eq;apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro j q
    obtain ⟨u,t⟩ := Finset.mem_filter.mp q
    have b := Finset.mem_range.mp u
    rw [← a,Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega : j+1≤ i+1))] at t
    exact Finset.notMem_empty j (z ▸ (show j∈visits A (i+1) y from
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),t⟩))
  intro b
  have v : i∈visits A (i+1) y := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_self _),by rwa [a]⟩
  simp [z] at v

theorem one (D : Budget) (A : ℕ → Finset ℕ) (i x : ℕ) (u : x<2^(i+1)) :
    left D A (i+1) x + left D A (i+1) (x+2^(i+1)) +
    2*(if x∈low A 0 i then fee i x else 0) ≤ 2*left D A i x := by
  have l := next (A:=A) (Nat.mod_eq_of_lt u)
  have r := next (A:=A) (y:=x+2^(i+1)) (x:=x) (i:=i) (by rw [Nat.add_mod_right,Nat.mod_eq_of_lt u])
  by_cases p : x∈low A 0 i
  · obtain ⟨a,b⟩ := Finset.mem_filter.mp p
    have f : free A i x := b
    rw [if_pos p,left,left,left,if_pos f,if_neg (show ¬free A (i+1) x from fun t => (l t).2 a),
      if_neg (show ¬free A (i+1) (x+2^(i+1)) from fun t => (r t).2 a)]
    linarith [enough D i x]
  rw [if_neg p]
  by_cases a : free A i x
  · unfold left
    have e := pair D i x
    rw [if_pos a]
    split_ifs <;> linarith [pos D (i+1) x,pos D (i+1) (x+2^(i+1)),pos D i x]
  unfold left
  rw [if_neg a,if_neg (show ¬free A (i+1) x from fun t => a (l t).1),
    if_neg (show ¬free A (i+1) (x+2^(i+1)) from fun t => a (r t).1)]
  norm_num

#print axioms one
end
end StripStopping
