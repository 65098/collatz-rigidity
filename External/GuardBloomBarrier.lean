-- Lean 4.30.0-rc2. Abstract shell sets only. No Collatz colours are claimed.
import GuardBloomWindow
namespace GuardBloomBarrier
open GuardSourceTower GuardSourceBloom Filter Classical
noncomputable section

def shell (h : ℕ) := Finset.Ico (2^h) (2*2^h)
def width (f : ℕ → ℕ) (i : ℕ) := f i+1+(i+2)
def hole (f : ℕ → ℕ) (h i : ℕ) := if width f i≤h then
    (shell h).filter fun y => y%2^(width f i)∈Finset.range (2^(f i+1)) else ∅
def blocked (f : ℕ → ℕ) (h : ℕ) := (Finset.range h).biUnion (hole f h)
def model (f : ℕ → ℕ) (h : ℕ) :=
  if h∈Set.range f then shell h \ blocked f h else ∅

theorem charge (f : ℕ → ℕ) (h i : ℕ) :
    ((hole f h i).card:ℝ)/2^h ≤ 1/2^(i+2) := by
  unfold hole;split
  next l =>
    have u := GuardSourceResidue.bound (S:=shell h) l
      (fun _ a => Finset.mem_Ico.mp a) (Finset.range (2^(f i+1)))
    rw [Finset.card_range,Nat.cast_pow,Nat.cast_ofNat,width,pow_add (2:ℝ) (f i+1) (i+2),
      ← div_div,div_self (by positivity)] at u
    exact u
  simp

theorem cut (f : ℕ → ℕ) (h : ℕ) : ((blocked f h).card:ℝ)/2^h ≤ 1/2 := by
  have z := Finset.sum_le_sum (s:=Finset.range h) (fun i _ => charge f h i)
  rw [← Finset.sum_div,← Nat.cast_sum] at z
  apply le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr
    (show (blocked f h).card≤_ from Finset.card_biUnion_le)) (by positivity)) (z.trans ?_)
  suffices ∀ n : ℕ, (∑ i∈Finset.range n, (1:ℝ)/2^(i+2)) + 1/2^(n+1)=1/2 by
    exact (le_add_of_nonneg_right (by positivity : (0:ℝ)≤1/2^(h+1))).trans (this h).le
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,← ih]
    rw [show n+2=n+1+1 by omega,pow_succ 2 (n+1)]
    ring

theorem thick (f : ℕ → ℕ) (i : ℕ) : 1/4 ≤ mass (model f) (f i) := by
  let h := f i
  have b := cut f h
  rw [div_le_iff₀ (by positivity)] at b
  have s : (shell h).card=2^h := by unfold shell;rw [Nat.card_Ico];omega
  have z : 2^h≤(shell h \ blocked f h).card+(blocked f h).card := by
    rw [← s];exact (Finset.card_le_card (show shell h⊆shell h \ blocked f h ∪ blocked f h by
      intro x v;by_cases q : x∈blocked f h
      · exact Finset.mem_union.mpr (.inr q)
      exact Finset.mem_union.mpr (.inl (Finset.mem_sdiff.mpr ⟨v,q⟩)))).trans (Finset.card_union_le _ _)
  have p : (2:ℝ)^h≤((shell h \ blocked f h).card:ℝ)+(blocked f h).card := by exact_mod_cast z
  change 1/4 ≤ mass (model f) h
  unfold mass model
  rw [if_pos (show h∈Set.range f from ⟨i,rfl⟩),le_div_iff₀ (by positivity),pow_succ]
  linarith

theorem barrier {W : ℕ → ℕ} (w : Tendsto W atTop atTop) :
    ∃ S : ℕ → Finset ℕ, (∀ h, S h⊆shell h) ∧ ¬Summable (mass S) ∧
      ∀ h, ∀ x∈S h, ¬Ext S (W h) 0 h x := by
  have a (i : ℕ) : ∃ h, i≤h ∧ i+2≤W h :=
    ((eventually_ge_atTop i).and (tendsto_atTop.mp w (i+2))).exists
  choose f g b using a
  refine ⟨model f,fun h => ?_,?_,?_⟩
  · unfold model;split
    · exact Finset.sdiff_subset
    simp
  · intro s
    obtain ⟨N,q⟩ := eventually_atTop.mp (s.tendsto_atTop_zero.eventually
      (gt_mem_nhds (by norm_num : (0:ℝ)<1/4)))
    exact (q (f N) (g N)).not_ge (thick f N)
  intro h x e t
  unfold model at e
  split at e
  next m =>
    obtain ⟨i,rfl⟩ := m
    obtain ⟨j,l,y,v,r⟩ := t
    have k : width f i≤j := by unfold width;have := b i;omega
    have sub := (Finset.mem_sdiff.mp e).1
    have z := (Finset.mem_Ico.mp sub).2
    rw [← pow_succ'] at z
    unfold model at v
    split at v
    next =>
      obtain ⟨d,n⟩ := Finset.mem_sdiff.mp v
      apply n
      refine Finset.mem_biUnion.mpr ⟨i,Finset.mem_range.mpr (by have := g i;omega),?_⟩
      rw [hole,if_pos k]
      apply Finset.mem_filter.mpr
      refine ⟨d,Finset.mem_range.mpr ?_⟩
      rw [← Nat.mod_mod_of_dvd y (Nat.pow_dvd_pow 2
        (show width f i≤f i+1+W (f i) from Nat.add_le_add_left (b i) _)),r,mul_zero,add_zero,
        width,Nat.mod_eq_of_lt (z.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)))]
      exact z
    simp at v
  simp at e
#print axioms cut
#print axioms thick
#print axioms barrier
end
end GuardBloomBarrier
