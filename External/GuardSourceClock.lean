-- Lean 4.30.0-rc2. Charge sources before extracting a matching.
import GuardMatchClock
import SourceBranch
namespace GuardSourceClock
open GuardMatchRows GuardMatchLines GuardMatchPower GateTest Filter StripClock SourceDensity
open StripClockCost IslandRestart IslandLadderLog Clock24 CrossScale Classical
noncomputable section

def D (j : ℕ) := 2^j/2
def Weight (j : ℕ) (S : ℕ → Finset ℕ) := ∑ h ∈ rows j, ((S h).card:ℝ)/2^h
def Common (j I J A B : ℕ) (S : ℕ → Finset ℕ) := ∀ h∈rows j, ∀ x∈S h,
  x∈pool h ∧ First (D j) x I ∧ First (D j) (x+1) J ∧
  odds x I=A ∧ odds (x+1) J=B ∧ I≤6*h ∧ J≤6*h

theorem place {j : ℕ} (f : ∀ h∈rows j, GuardClockReuse.Fits h (h/2))
    {h x : ℕ} (u : h∈rows j) (g : x∈pool h) :
    ∃ I J, Slot (last j) (D j) I ∧ Slot (last j) (D j) J ∧
      First (D j) x I ∧ First (D j) (x+1) J ∧ I≤6*h ∧ J≤6*h := by
  have p := (Finset.mem_filter.mp g).2
  have l := (Finset.mem_Ico.mp u).1
  have e := (f h u).2.1
  have a : D j+7*step h≤h := by unfold D;omega
  have t : 0<step h := Nat.mul_pos (by decide : 0<32768) (Nat.succ_pos _)
  have b : ¬IslandLadder.Fail (step h) h x := fun v => p.1.2 (.inl v)
  have c : ¬IslandLadder.Fail (step h) h (x+1) := fun v => p.1.2 (.inr v)
  obtain ⟨I,v,s⟩ := IslandLadderPort.ceiling b t a
  obtain ⟨J,w,z⟩ := IslandLadderPort.ceiling c t a
  have lift (i : ℕ) (y : Slot h (D j) i) : Slot (last j) (D j) i := by
    obtain ⟨r,l,n,q,o⟩ := y
    have := (fixed u).2
    unfold span at this
    exact ⟨r,l,n,by omega,by omega⟩
  exact ⟨I,J,lift _ (StripClock.place t b (fun r => p.2 (.inl r)) a s),
    lift _ (StripClock.place t c (fun r => p.2 (.inr r)) a z),s,z,v,w⟩

theorem partition (j : ℕ) (f : ∀ h∈rows j, GuardClockReuse.Fits h (h/2)) :
    ∃ I J A B S, Common j I J A B S ∧ live j≤(span (last j):ℝ)^2*Weight j S := by
  obtain ⟨m,o⟩ := window (last j) (D j)
  let R := Finset.Ico m (m+span (last j))
  let P := R ×ˢ R
  let U := fun (i : ℕ × ℕ) h => (pool h).filter (fun x =>
    First (D j) x i.1 ∧ First (D j) (x+1) i.2 ∧ i.1≤6*h ∧ i.2≤6*h)
  have v : m∈R := Finset.mem_Ico.mpr ⟨le_rfl,by unfold span;omega⟩
  obtain ⟨i,b,y⟩ := Finset.exists_max_image P (fun a => Weight j (U a))
    ⟨(m,m),Finset.mem_product.mpr ⟨v,v⟩⟩
  have same : ∃ A B, Common j i.1 i.2 A B (U i) := by
    by_cases z : ∃ h∈rows j, (U i h).Nonempty
    · obtain ⟨h,_,x,c⟩ := z
      obtain ⟨_,l,r,_⟩ := Finset.mem_filter.mp c
      refine ⟨odds x i.1,odds (x+1) i.2,fun h _ y q => ?_⟩
      obtain ⟨e,g,t,w⟩ := Finset.mem_filter.mp q
      exact ⟨e,g,t,JointClock.unique g l,JointClock.unique t r,w⟩
    exact ⟨0,0,fun h a x q => (z ⟨h,a,x,q⟩).elim⟩
  obtain ⟨A,B,z⟩ := same
  refine ⟨i.1,i.2,A,B,U i,z,?_⟩
  have e := Finset.sum_le_sum y
  rw [Finset.sum_const,nsmul_eq_mul,show P.card=span (last j)^2 by simp [P,R,pow_two],
    Nat.cast_pow] at e
  apply le_trans _ e
  unfold Weight
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro h l
  have v : pool h ⊆ P.biUnion (fun k => U k h) := by
    intro x g
    obtain ⟨I,J,s,t,u⟩ := place f l g
    exact Finset.mem_biUnion.mpr ⟨(I,J),Finset.mem_product.mpr
      ⟨Finset.mem_Ico.mpr (o I s),Finset.mem_Ico.mpr (o J t)⟩,Finset.mem_filter.mpr ⟨g,u⟩⟩
  rw [SourceDensity.size,← Finset.sum_div,← Nat.cast_sum]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr ((Finset.card_le_card v).trans
    Finset.card_biUnion_le)) (by positivity)

theorem forced (bad : ∃ x, 0<x ∧ ¬Converges x) (b : ℕ → ℝ) (s : Summable b) :
    ∃ᶠ j in atTop, ∃ I J A B S, Common j I J A B S ∧
      b j<(span (last j):ℝ)^2*Weight j S := by
  obtain ⟨H,q⟩ := eventually_atTop.mp GuardClockSix.fitsEventually
  apply ((GuardMatchRows.often bad s).and_eventually (eventually_ge_atTop H)).mono
  rintro j ⟨l,g⟩
  obtain ⟨I,J,A,B,S,u,v⟩ := partition j fun h m => q h
    (g.trans ((Nat.lt_two_pow_self (n:=j)).le.trans (Finset.mem_Ico.mp m).1))
  exact ⟨I,J,A,B,S,u,l.trans_le v⟩
#print axioms partition
#print axioms forced
end
end GuardSourceClock
