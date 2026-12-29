import Proofs.FanOnset
import Proofs.HighBranch
import Proofs.GuardControl
import BranchDensity
import Proofs.TwinDeficit

namespace TwinDensity
open FloorRoot PrimitiveRoots PortGap TwinDeficit Clock24 CrossScale

/-- All strict minima together omit a positive fraction of every large shell.
The minimum itself is assumed to lie on a cycle. -/
theorem missing {a t : Nat} (m : Minimum a) (p : 0<t) (e : run a t=a) :
    ∃ C L : Nat, ∀ N≥L,
      C*tally (fun i => Covered a (N+i)) N + N ≤
        C*tally (fun i => Hits a (N+i)) N := by
  obtain ⟨b,h⟩ := existsHole m p e
  obtain ⟨C,L,r⟩ := FloorRootDensity.shell b h.1 h.2.1
  refine ⟨C,L,?_⟩
  intro N l
  have k : N ≤ C*tally (fun i => Hits b (N+i)) N := r N l
  have x := Nat.mul_le_mul_left C (full m p e h N)
  rw [Nat.mul_add] at x
  exact Nat.le_trans (Nat.add_le_add (Nat.le_refl _) k) x

/-- Even after requiring stable sources, positive mass remains outside the
pool on the shells selected for this particular omitted branch. -/
theorem stableMissing {a t : Nat} (m : Minimum a) (p : 0<t) (e : run a t=a) :
    ∃ b, Hole a b ∧ BranchDensity.Frequent a b (fun x => ¬Covered a x) := by
  obtain ⟨b,h⟩ := existsHole m p e
  refine ⟨b,h,BranchDensity.restrict m h.2.1 h.2.2.1 _ ?_⟩
  rintro x q ⟨y,g,hits⟩
  exact h.2.2.2 x q.1 y g hits

/-- A countable collection of disjoint basins. Each has its own constants. -/
theorem sequence {a t : Nat} (m : Minimum a) (p : 0<t) (e : run a t=a) :
    ∃ b : Nat → Nat,
      (∀ i, Hole a (b i) ∧ BranchDensity.Frequent a (b i) (fun x => ¬Covered a x)) ∧
      ∀ i j x, Hits (b i) x → Hits (b j) x → i=j := by
  have ex (i : Nat) : ∃ b, Cut a (3*(i+1)) b := by
    have r := (StablePorts.adjacent m p e).2.1
    exact progression m p e _ (by omega) (by omega)
  choose b q using ex
  refine ⟨b,?_,?_⟩
  · intro i
    have h := (q i).1
    refine ⟨h,BranchDensity.restrict m h.2.1 h.2.2.1 _ ?_⟩
    rintro x s ⟨y,g,hits⟩
    exact h.2.2.2 x s.1 y g hits
  · intro i j x u v
    have := separate m p e (q i) (q j) u v
    omega

open StableEntry SpineFan GateTest OddCharge WordCover Classical

def GuardedHigh (a B x : Nat) :=
  Hits a x ∧ Guard a x ∧ HighMinimum a B x

theorem highBranch {a : Nat} (m : Minimum a) (B : Nat) :
    ∃ C L : Nat, ∀ N≥L, N ≤ C*tally (fun i => GuardedHigh a B (N+i)) N := by
  obtain ⟨b,o,u,r,g⟩ := HighBranch.existsTarget m B
  obtain ⟨C,L,h⟩ := FloorRootDensity.shell b o u
  refine ⟨C,L,?_⟩
  intro N l
  have s : N ≤ C*tally (fun i => Hits b (N+i)) N := h N l
  apply Nat.le_trans s
  apply Nat.mul_le_mul_left
  unfold tally
  apply HubVariance.mono
  intro i _
  by_cases y : Hits b (N+i)
  · have k := CycleArms.trans y r
    have z : GuardedHigh a B (N+i) := ⟨k,protect m k,g _ y⟩
    simp [bit,y,z]
  · simp [bit,y]

/-- One fixed cutoff per root. Constants may depend on the cutoff. -/
theorem fixedCut :
    (∀ x, 0<x → Converges x) ↔
    ∀ a, 1<a → ∃ B, ∀ C L : Nat, ∃ N≥L,
      C*tally (fun i => GuardedHigh a B (N+i)) N < N := by
  constructor
  · intro h a p
    refine ⟨0,?_⟩
    intro C L
    refine ⟨L+1,by omega,?_⟩
    have no (i : Nat) : ¬GuardedHigh a 0 (L+1+i) :=
      fun w => GuardControl.nonconverges p (GuardControl.root w.2.1 w.1) (h a (by omega))
    have z : tally (fun i => GuardedHigh a 0 (L+1+i)) (L+1)=0 := by
      unfold tally
      simp only [bit,if_neg (no _)]
      exact Competition.empty _
    rw [z,Nat.mul_zero]
    omega
  · intro q x pos
    apply Classical.byContradiction
    intro bad
    obtain ⟨a,m,_⟩ := FloorRoot.minimum ⟨x,pos,bad⟩
    obtain ⟨B,r⟩ := q a m.1
    obtain ⟨C,L,h⟩ := highBranch m B
    obtain ⟨N,l,t⟩ := r C L
    exact Nat.not_lt_of_ge (h N l) t

/-- Allowing the cutoff to depend on C and L changes the question:
the reordered statement already follows from finite counting. -/
theorem movingCut (a : Nat) (p : 1<a) (C L : Nat) :
    ∃ B N : Nat, L≤N ∧ C*tally (fun i => GuardedHigh a B (N+i)) N < N := by
  let r := 100+C+L
  let B := 2^(5040*r)-1
  have big : 100≤r := by unfold r;omega
  have lo : L<2^(2^r) := Nat.lt_trans
    (Nat.lt_of_le_of_lt (by unfold r;omega : L≤r) Nat.lt_two_pow_self) Nat.lt_two_pow_self
  have hi : C<2^(3*r) := Nat.lt_of_le_of_lt (by unfold r;omega : C≤3*r) Nat.lt_two_pow_self
  apply Classical.byContradiction
  intro no
  have bound (N : Nat) (l : L≤N) : N≤C*tally (fun i => GuardedHigh a B (N+i)) N :=
    Nat.le_of_not_gt fun q => no ⟨B,N,l,q⟩
  exact (FanOnset.onset (GuardedHigh a B) (by omega : 0<a) big (rfl : B=2^(5040*r)-1)
    (fun _ h => h.2.2) bound).elim (Nat.not_lt_of_ge (Nat.le_of_lt lo)) (Nat.not_le_of_gt hi)

theorem cycleBypass {a t : Nat} (m : Minimum a) (p : 0<t) (e : run a t=a) (B : Nat) :
    ∃ C L : Nat, ∀ N≥L, N ≤ C*tally (fun i =>
      GuardedHigh a B (N+i) ∧ ¬Covered a (N+i) ∧
      ∀ z j y, Hits z a → PortMinimum.Min z j y → y<2^j*z → Hits y (N+i) → y≤a) N := by
  obtain ⟨b,h,g⟩ := HoleThreshold.coexist m p e B
  obtain ⟨C,L,q⟩ := FloorRootDensity.shell b h.1 h.2.1
  refine ⟨C,L,?_⟩
  intro N l
  have v : N≤C*tally (fun i => Hits b (N+i)) N := q N l
  apply Nat.le_trans v
  apply Nat.mul_le_mul_left
  unfold tally
  apply HubVariance.mono
  intro i _
  have mono {P Q : Prop} (imp : P → Q) : bit P ≤ bit Q := by
    by_cases w : P
    · simp [bit,w,imp w]
    · simp [bit,w]
  apply mono
  intro r
  have u := CycleArms.trans r h.2.2.1
  refine ⟨⟨u,protect m u,(g _ r).1⟩,?_,(g _ r).2⟩
  rintro ⟨y,k,w⟩
  exact h.2.2.2 _ r y k w

open Lean in
run_cmd do
  let env ← getEnv
  for n in #[`TwinDensity.movingCut, `TwinDensity.cycleBypass, `FanOnset.onset,
      `TwinDensity.fixedCut, `TwinDensity.highBranch, `HighBranch.existsTarget,
      `TwinDensity.missing, `TwinDensity.stableMissing, `TwinDensity.sequence,
      `TwinDeficit.full, `PortGap.progression, `PortGap.separate] do
    let some ci := env.find? n | throwError "Missing {n}"
    unless ci.isTheorem do throwError "Not a theorem {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {axs}"
    logInfo m!"Checked {n} {axs}"
end TwinDensity
