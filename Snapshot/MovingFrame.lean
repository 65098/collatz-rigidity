-- Lean 4.19.0, GatePacking, SharedTrace, WindowCatch.
-- No mixing or density assumptions. N is the left end of the shell.
import WindowCatch
import GatePacking
namespace MovingFrame
open CrossScale Clock24 PrimitiveRoots FloorUnion FloorVisits OddCharge
open WordCover Classical SharedTrace WindowCatch

def Safe (B t x : Nat) := ∀ j<t, B<run x j
def Frame (B H t x : Nat) := Safe B t x ∧ run x t<H
def Slice (B t N z q i : Nat) :=
  Safe B t (N+i) ∧ run (N+i) t=z ∧ odds (N+i) t=q

theorem width (B t N z q W : Nat) (cap : t*(2*N)<(3*B+4)*W) :
    tally (Slice B t N z q) N ≤ W := by
  by_cases h : ∃ i, Slice B t N z q i
  · obtain ⟨i,⟨a,b,c⟩,l⟩ := least h
    unfold tally
    apply cover _ (fun r y => y=i+r)
    · intro j g p
      have k := l j p
      obtain ⟨_,e,f⟩ := p
      have m := ForkCollision.separation (b.trans e.symm)
        (c.trans f.symm) (M:=B) (fun r u _ => a r u)
      have v := Nat.mul_le_mul (Competition.oddsBound (N+i) t) (show N+j≤2*N by omega)
      have y : N+j<N+i+W := by
        apply Nat.lt_of_mul_lt_mul_left (a:=3*B+4)
        rw [Nat.mul_add _ (N+i) W];omega
      exact ⟨j-i,by omega,by omega⟩
    · intros;omega
  · have a (i) : ¬Slice B t N z q i := fun e => h ⟨i,e⟩
    simp only [tally,bit,if_neg (a _),Competition.empty,Nat.zero_le]

theorem image (B H t N W : Nat) (P : Nat → Prop)
    (cap : t*(2*N)<(3*B+4)*W) :
    tally (fun i => Frame B H t (N+i) ∧ P (run (N+i) t)) N ≤
      W*(t+1)*tally P H := by
  apply sumCover _ _ (fun z i => Safe B t (N+i) ∧ run (N+i) t=z)
  · rintro i _ ⟨⟨a,b⟩,p⟩
    exact ⟨_,b,p,a,rfl⟩
  · intro z _ _
    apply GatePacking.union _ (Slice B t N z)
    · rintro i _ ⟨a,b⟩
      have h := Competition.oddsBound (N+i) t
      exact ⟨_,Nat.lt_succ_of_le h,a,b,rfl⟩
    · exact fun q _ => width B t N z q W cap

-- The bad frame is charged only once and has no dependence on U.
theorem lists (B l t N W k m : Nat) (U : Nat → Nat)
    (cap : t*(2*N)<(3*B+4)*W) (depth : 9*k≤l) :
    20^k*tally (fun i => Seen (N+i) t m U) N ≤
      20^k*tally (fun i => ¬Frame B (2^l) t (N+i)) N +
      W*(t+1)*(22*(19^k*2^l)+20^k*(9*k*m)) := by
  have a : tally (fun i => Seen (N+i) t m U) N ≤
      tally (fun i => ¬Frame B (2^l) t (N+i)) N +
      tally (fun i => Frame B (2^l) t (N+i) ∧ Trace m U (run (N+i) t)) N := by
    unfold tally
    rw [← TripleAverage.add]
    apply HubVariance.mono
    intro i _
    dsimp only
    rw [exactTime]
    by_cases p : Frame B (2^l) t (N+i)
    · simp [bit,p]
    · simp [bit,p];split <;> omega
  apply Nat.le_trans (Nat.mul_le_mul_left _ a)
  rw [Nat.mul_add]
  apply Nat.add_le_add_left
  apply Nat.le_trans (Nat.mul_le_mul_left _ (image B _ t N W (Trace m U) cap))
  rw [Nat.mul_left_comm]
  exact Nat.mul_le_mul_left _ (traceBudget _ _ _ _ depth)

-- A new low frame bound can be checked by counting bad endpoints of the
-- previous frame. No distributional assumption on the preceding histories.
theorem block (B H t N W r C K : Nat) (Bad : Nat → Prop)
    (cap : t*(2*N)<(3*B+4)*W) (dec : C≤B)
    (good : ∀ y<H, ¬Bad y → Frame C K r y) :
    tally (fun i => ¬Frame C K (t+r) (N+i)) N ≤
    tally (fun i => ¬Frame B H t (N+i)) N + W*(t+1)*tally Bad H := by
  apply Nat.le_trans _ (Nat.add_le_add_left (image B H t N W Bad cap) _)
  unfold tally
  rw [← TripleAverage.add]
  apply HubVariance.mono
  intro i _
  dsimp only
  by_cases a : Frame B H t (N+i)
  · by_cases b : Bad (run (N+i) t)
    · simp [bit,a,b];split <;> omega
    have p := good _ a.2 b
    have h : Frame C K (t+r) (N+i) := by
      refine ⟨?_,by rw [shifted];exact p.2⟩
      intro j l
      by_cases q : j<t
      · exact Nat.lt_of_le_of_lt dec (a.1 j q)
      · have w := p.1 (j-t) (by omega)
        rwa [← shifted,Nat.add_sub_of_le (by omega)] at w
    simp [bit,h]
  · simp [bit,a];split <;> omega

theorem lowAncestor {x t m : Nat} :
    Seen x t m (fun i => i) ↔ ∃ j≤t, ∃ y<m, ∃ s, run y s=run x j := by
  rfl

-- In particular, one list of H possible snapshot values covers every
-- source with a snapshot below H, irrespective of the past.
theorem allValues {y H t : Nat} (h : run y t<H) :
    Seen y t H (fun i => i) := (exactTime ..).mpr ⟨_,h,0,rfl⟩

#print axioms width
#print axioms image
#print axioms lists
#print axioms block
#print axioms lowAncestor
#print axioms allValues
end MovingFrame
