-- Lean 4.30.0-rc2. Square blocks generalized from StripRoot to the union of all clocks.
-- Uniform square-root bound on the strip ledger, without any exit coverage.
import StripPartition
import GuardClockGates
namespace GuardClockPool
open GateTest GuardArmStrip ExitRecord PrimitiveRoots OddCharge WordCover Classical
open GuardRunStack GuardClockWall GuardClockMeter StripPartition
noncomputable section
def row (h : ℕ) :=
  (tally (fun x => 2^h≤x ∧ screen 1 x) (2*2^h):ℝ)/2^h
theorem crude (h : ℕ) : row h ≤ 2 := by
  have e : tally (fun x => 2^h≤x ∧ screen 1 x) (2*2^h)≤2*2^h := by
    apply FloorUnion.cover _ (fun j i => j=i)
    · exact fun i b _ => ⟨_,b,rfl⟩
    · intro _ _ _ _ _ _ x y;omega
  unfold row;rw [div_le_iff₀ (by positivity)]
  exact_mod_cast e

theorem atHeight (h k : ℕ) (p : k+1≤h) :
    row h ≤ 2*((tally (SummitResidue.Bad k) (2^k):ℝ)/2^k) := by
  have a : tally (fun x => 2^h≤x ∧ screen 1 x) (2*2^h) ≤
      2^(h+1-k)*tally (SummitResidue.Bad k) (2^k) := by
    rw [← AdjacentSmall.repeatCount _ _ (Nat.two_pow_pos _) (2^(h+1-k)),← pow_add,
        Nat.sub_add_cancel (by omega),pow_succ']
    apply HubVariance.mono
    intro i _
    by_cases e : 2^h≤ i ∧ screen 1 i
    · have z := lateActive (by decide : 1≤1)
        (le_trans (Nat.pow_le_pow_right (by decide : 0<2) p) e.1)
        e.2
      simp [bit,e,z]
    · simp [bit,e]
  unfold row
  apply le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr a) (by positivity))
  push_cast
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  rw [mul_right_comm,← pow_add,Nat.sub_add_cancel (by omega),pow_succ']
  exact le_of_eq (by ring)

theorem layers : ∃ C : ℝ, 0≤C ∧ ∀ k : ℕ, (∑ h ∈ Finset.range (k^2+1), row h) ≤ 2+C*k := by
  obtain ⟨D,d,b⟩ := ActiveWalk.allBad
  refine ⟨4+8*D,by linarith,?_⟩
  intro k
  induction k with
  | zero =>
    change (∑ h ∈ Finset.range (0^2+1),row h)≤_
    simpa using crude 0
  | succ k ih =>
    have cap (i : ℕ) : ((k:ℝ)+1)*row (k^2+1+i)≤2+4*D := by
      by_cases z : k=0
      · subst k;push_cast;linarith [crude (1+i)]
      have u := mul_le_mul_of_nonneg_left (atHeight (k^2+1+i) (k^2) (by omega))
        (Nat.cast_nonneg (α:=ℝ) k)
      have g := b k (by omega)
      linarith [crude (k^2+1+i)]
    have aux : ∑ i ∈ Finset.range (2*k+1),row (k^2+1+i)≤4+8*D := by
      apply le_of_mul_le_mul_left _ (show 0<(k:ℝ)+1 by positivity)
      rw [Finset.mul_sum]
      apply le_trans (Finset.sum_le_sum (s:=Finset.range (2*k+1)) (fun i _ => cap i))
      rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
      push_cast
      nlinarith [Nat.cast_nonneg (α:=ℝ) k]
    change (∑ h ∈ Finset.range ((k+1)^2+1), row h) ≤ _
    rw [show (k+1)^2+1=k^2+1+(2*k+1) by ring,Finset.sum_range_add,Nat.cast_succ]
    change (∑ h ∈ Finset.range (k^2+1), row h)≤_ at ih
    linarith


def U (N h x : ℕ) := (2^h≤x ∧ screen 1 x) ∧ (h≤3*N ∨ ¬Both h x)
def slice (N R A h x : ℕ) := U N h x ∧ enough R A x
def volume (N R A H : ℕ) := ∑ h ∈ Finset.range H, rate (slice N R A) h

theorem support {N A h x : ℕ} (l : 2^h≤x) (s : screen 1 x)
    (b : ∃ y, (y=x ∨ y=x+1) ∧ ∃ L≤N, ∃ K≤N, ∃ a, InverseExit.Bill L A K y a) :
    U N h x := by
  refine ⟨⟨l,s⟩,or_iff_not_imp_left.mpr ?_⟩
  intro t p
  obtain ⟨y,w,L,r,K,z,a,f⟩ := b
  have v : L≤2^(h/2) := le_trans (by omega : L≤h/2) Nat.lt_two_pow_self.le
  have g : Good h y := by rcases w with rfl|rfl;exact p.1;exact p.2
  have := (GuardClockExit.bill (by omega : 2^h≤y) g v f).1
  omega

theorem subset {N R A T L h x : ℕ} (e : A≤N) (q : counted R A T L h x) :
    slice N R A h x := by
  refine ⟨support (A:=A) q.1.1 (.inr ⟨T,L,q.1.2⟩) ?_,q.2⟩
  rcases q.2 with ⟨_,_,a,_,b,_⟩|⟨_,_,a,_,b,_⟩
  · exact ⟨x,.inl rfl,_,(Nat.sqrt_le_self A).trans e,A,e,a,b⟩
  · exact ⟨x+1,.inr rfl,_,(Nat.sqrt_le_self A).trans e,A,e,a,b⟩

theorem budget : ∃ C : ℝ, 0≤C ∧ ∀ N H : ℕ,
    (∑ h ∈ Finset.range H, rate (U N) h) ≤ GuardClockMeter.loss+2+C*((3*N).sqrt+1:ℝ) := by
  obtain ⟨C,p,w⟩ := layers
  refine ⟨C,p,fun N H => ?_⟩
  let k := (3*N).sqrt+1
  have b : 3*N<k^2 := by rw [pow_two];exact Nat.lt_succ_sqrt _
  let f := fun h => if h≤3*N then row h else 0
  have u (h : ℕ) : rate (U N) h ≤ fee 0 h+fee 1 h+f h := by
    by_cases c : h≤3*N
    · have d : rate (U N) h=row h := by unfold rate row;rw [show U N h=(fun x => 2^h≤x ∧ screen 1 x) by funext x;simp [U,c]]
      rw [d,show f h=row h from if_pos c]
      exact le_add_of_nonneg_left (by unfold fee rate;positivity)
    rw [show f h=0 from if_neg c,add_zero]
    unfold rate fee
    unfold rate
    rw [← add_div,← Nat.cast_add]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Nat.cast_le.mpr
    apply (GuardRunPack.split _ (fun x => GuardClockTail.breach h (0+x) h) _).trans
    apply Nat.add_le_add_left
    unfold tally;apply HubVariance.mono
    intro x _
    by_cases q : U N h x ∧ ¬GuardClockTail.breach h (0+x) h
    · have a := q.1.2.resolve_left c
      have d : GuardClockTail.breach h (1+x) h := by
        rw [add_comm];by_contra z;exact a ⟨by simpa [Good] using q.2,z⟩
      rw [show bit (U N h x ∧ ¬GuardClockTail.breach h (0+x) h)=1 from if_pos q,show bit (GuardClockTail.breach h (1+x) h)=1 from if_pos d]
    exact (show bit (U N h x ∧ ¬GuardClockTail.breach h (0+x) h)=0 from if_neg q).le.trans (Nat.zero_le _)
  apply le_trans (Finset.sum_le_sum (s:=Finset.range H) (fun i _ => u i))
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,add_assoc GuardClockMeter.loss]
  apply add_le_add
  · exact add_le_add ((paid 0).sum_le_tsum _ (fun _ _ => by unfold fee rate;positivity))
      ((paid 1).sum_le_tsum _ (fun _ _ => by unfold fee rate;positivity))
  apply le_trans _ (by simpa [k] using w k : (∑ i ∈ Finset.range (k^2+1), row i) ≤ _)
  unfold f;rw [← Finset.sum_filter]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro i a;have := (Finset.mem_filter.mp a).2;exact Finset.mem_range.mpr (by omega)
  intro i _ _;unfold row;positivity

-- Adapted from StripPartition.both.
theorem two (S : Finset ℕ) (R : ℕ) (clean : ∀ A∈S, ¬lossAt R A)
    (N h n : ℕ) :
    (∑ A ∈ S, tally (slice N R A h) n)≤2*tally (fun x => U N h x) n := by
  unfold tally
  induction n with
  | zero => simp [bill]
  | succ n ih =>
    simp only [bill,Finset.sum_add_distrib,mul_add]
    apply Nat.add_le_add ih
    by_cases q : U N h n
    · rw [show bit (U N h n)=1 by simp [bit,q],Nat.mul_one]
      apply le_trans _ (Nat.add_le_add (one S R clean n) (one S R clean (n+1)))
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro A _
      simp only [slice,q,true_and,enough,bit]
      split <;> split <;> split <;> first | omega | rename_i u v w;exact (u.elim v w).elim
    · simp [slice,bit,q]

theorem aggregate : ∃ C : ℝ, 0≤C ∧ ∀ (S : Finset ℕ) (N R H : ℕ),
    (∀ A∈S, ¬lossAt R A) →
    (∑ A ∈ S, volume N R A H) ≤ 2*(GuardClockMeter.loss+2+C*((3*N).sqrt+1:ℝ)) := by
  obtain ⟨C,p,w⟩ := budget
  refine ⟨C,p,fun S N R H clean => ?_⟩
  apply le_trans _ (mul_le_mul_of_nonneg_left (w N H) (by norm_num : (0:ℝ)≤2))
  unfold volume rate
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro h _
  simp only [div_eq_mul_inv,← Finset.sum_mul,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast two S R clean N h _

theorem part_le {N A : ℕ} (e : A≤N) (R T L : ℕ) :
    part R A T L ≤ volume N R A (T+2) := by
  apply Finset.sum_le_sum
  intro h _
  unfold rate
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  unfold tally;apply HubVariance.mono
  intro x _
  by_cases b : counted R A T L h x
  · simp [bit,b,subset e b]
  simp [bit,b]

theorem joint : ∃ C : ℝ, 0≤C ∧ ∀ (S : Finset ℕ) (N R : ℕ),
    (∀ A∈S, A≤N) → (∀ A∈S, ¬lossAt R A) → ∀ T L : ℕ → ℕ,
    (∑ A ∈ S, part R A (T A) (L A)) ≤ 2*(GuardClockMeter.loss+2+C*((3*N).sqrt+1:ℝ)) := by
  obtain ⟨C,p,w⟩ := aggregate
  refine ⟨C,p,fun S N R m clean T L => ?_⟩
  apply le_trans _ (w S N R (S.sup T+2) clean)
  apply Finset.sum_le_sum
  intro A a
  exact (part_le (m A a) _ _ _).trans (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (Nat.add_le_add_right (Finset.le_sup (f:=T) a) 2))
    (fun _ _ _ => by unfold rate;positivity))

#print axioms support
#print axioms budget
#print axioms joint
end
end GuardClockPool
