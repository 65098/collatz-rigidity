import SpineRecord
import WidePacking
import Proofs.AntichainMass

/-!
A visit need not be the first visit to the spine, or even precede it.
A record fixes the entire clock class of its synchronous visitors.
All results about visitors assume an injective spine; periodic spines
are not covered.  The packing argument itself makes no such assumption.
-/
namespace ClockProgress
open CrossScale Clock24 WordCover WordClasses OddCharge PackingEnergy
open Classical

def Free (x : Nat) := ∀ i j, run x i = run x j → i=j

def Visitor (x z s b : Nat) :=
  (∃ n, FirstClock.AtTime x b s n) ∧ ∃ j, run b j=z

/-- The record uses additions so impossible negative clocks cannot be truncated. -/
def Record (x d z s h : Nat) := ∃ a,
  run z a = run x (d+a) ∧ h + odds z a + s = odds x (d+a)

theorem visitorKey {x d z s h b : Nat} (free : Free x) (r : Record x d z s h) :
    Visitor x z s b ↔ key d b = (z,h) := by
  obtain ⟨a,g,o⟩ := r
  constructor
  · rintro ⟨⟨n,p⟩,j,e⟩
    have w := SpineRecord.necessary (i:=j) free p (by rw [e];exact g : run (run b j) a=run x (d+a))
    rw [e] at w
    have : j=d := by omega
    subst j
    exact Prod.ext e (show odds b d=h by omega)
  · intro p
    have e : run b d=z := congrArg Prod.fst p
    have v : odds b d=h := congrArg Prod.snd p
    have q : run (run b d) a=run x (d+a) := by rw [e,g]
    exact ⟨(SpineRecord.exactRecord free q).mpr ⟨rfl,by rw [v,e,o]⟩,d,e⟩

/-- Every visitor is a permanent omission, hence missed at every height. -/
theorem permanent {x z s b : Nat} (free : Free x) (p : Visitor x z s b) :
    FoldShell.live b = 1 ∧ ∀ H, FoldShell.miss H b=1 := by
  obtain ⟨⟨n,g⟩,_⟩ := p
  have no : ¬∃ j, run b j=1 := by
    intro r
    obtain ⟨k,h⟩ := (reach b n).mp r
    rw [g.1,← shifted] at h
    have e : run x (n+k+2) = run x (n+k) := by
      rw [shifted,h]; decide
    have := free _ _ e
    omega
  have u : FoldShell.live b=1 := by simp [FoldShell.live,no]
  refine ⟨u,fun H => ?_⟩
  have bad : ¬ HeightGain.Safe H b := fun ⟨j,g,_⟩ => no ⟨j,g⟩
  simp [FoldShell.miss,bad]

noncomputable def visitors (x z s b B : Nat) :=
  bill (fun i => bit (Visitor x z s (b+i))) B

theorem visitorSize {x d z s h : Nat} (free : Free x) (r : Record x d z s h)
    (b B : Nat) : visitors x z s b B = size d b B (z,h) := by
  unfold visitors size mass
  apply Competition.sumEq
  intro i _
  simp [bit,visitorKey free r]

/-- A list of distinct record labels at depth d draws on a single charge
budget, regardless of how many odd clocks and endpoints it contains. -/
theorem simultaneous (x d b q m : Nat) (z s h : Nat → Nat) (free : Free x)
    (records : ∀ j<m, Record x d (z j) (s j) (h j))
    (labels : ∀ j<m, ∀ l<m, z j=z l → s j=s l → j=l) :
    2*bill (fun j => 3^(h j) * (visitors x (z j) (s j) b (q*2^d))^2) m ≤
      q*((d+2)*4^d) := by
  let B := q*2^d
  let f := fun j i => if key d (b+i)=(z j,h j) then charge d (b+i) else 0
  have a : bill (fun j => 3^(h j) * (visitors x (z j) (s j) b B)^2) m ≤
      bill (fun j => bill (f j) B) m := by
    apply HubVariance.mono
    intro j hj
    rw [visitorSize free (records j hj)]
    have t := triangular d b B (z j,h j) 0 (fun _ _ _ => Nat.zero_le _)
    simpa only [Nat.mul_zero,Nat.zero_mul,Nat.add_zero] using t
  rw [TripleAverage.swap f] at a
  have c : bill (fun i => bill (fun j => f j i) m) B ≤
      bill (fun i => charge d (b+i)) B := by
    apply HubVariance.mono
    intro i hi
    let P := fun j => key d (b+i)=(z j,h j)
    have u : ∀ j<m, ∀ l<m, P j → P l → j=l := by
      intro j hj l hl p r
      have e : z j=z l := congrArg Prod.fst (Eq.trans (Eq.symm p) r)
      have a1 := (visitorKey free (records j hj)).mpr p
      have a2 := (visitorKey free (records l hl)).mpr r
      obtain ⟨n,g⟩ := a1.1
      obtain ⟨k,t⟩ := a2.1
      have w := (SpineShift.lock free g.1 t.1).2
      have := g.2
      have v := t.2
      exact labels j hj l hl e (by omega)
    have t := Nat.mul_le_mul_left (charge d (b+i)) (CollatzResearch.exclusiveBill P m u)
    rw [← TripleAverage.scale,Nat.mul_one] at t
    apply Nat.le_trans _ t
    apply HubVariance.mono
    intro j _
    by_cases p : P j
    · simp [f,show key d (b+i)=(z j,h j) from p,bit,p]
    · simp [f,show key d (b+i)≠(z j,h j) from p,bit,p]
  rw [← WidePacking.longBudget d b q]
  exact Nat.mul_le_mul_left _ (Nat.le_trans a c)

/-- Charge can only grow along a trajectory. -/
theorem chargeMono {d D : Nat} (y : Nat) (p : d≤D) :
    charge d y ≤ charge D y := by
  induction D with
  | zero => rw [show d=0 by omega]; exact Nat.le_refl _
  | succ D ih =>
    by_cases h : d=D+1
    · rw [h]; exact Nat.le_refl _
    apply Nat.le_trans (ih (by omega))
    have u := Nat.pow_le_pow_right (by decide : 0<3)
      (show odds y D ≤ odds y (D+1) by rw [odds];omega)
    unfold charge
    rw [exactLoss]
    have hpos := Nat.zero_le (2^D)
    split <;> omega

/-- An off-spine predecessor of the (t+1)-st point of x. -/
def Port (x w t : Nat) := T w = run x (t+1) ∧ w ≠ run x t

theorem portLive {x w t y d h : Nat} (free : Free x) (p : Port x w t)
    (e : key d y=(w,h)) : FoldShell.live y=1 := by
  have eq : run y (d+1)=run x (t+1) := by
    have u : run y d=w := congrArg Prod.fst e
    rw [run,u,p.1]
  have no : ¬∃ j, run y j=1 := by
    intro r
    obtain ⟨k,h⟩ := (reach y (d+1)).mp r
    rw [eq,← shifted] at h
    have z : run x (t+1+k+2)=run x (t+1+k) := by rw [shifted,h]; decide
    have := free _ _ z
    omega
  simp [FoldShell.live,no]

/-- Distinct entry labels cannot charge the same source, even with different
path lengths, different spine indices and different odd counts. -/
theorem disjoint {x w z t u y d e h k : Nat} (free : Free x)
    (p : Port x w t) (q : Port x z u) (a : key d y=(w,h)) (b : key e y=(z,k)) :
    t=u ∧ d=e ∧ h=k := by
  have v : SpineShift.Arr w y d h := ⟨congrArg Prod.fst a,congrArg Prod.snd a⟩
  have r : SpineShift.Arr z y e k := ⟨congrArg Prod.fst b,congrArg Prod.snd b⟩
  have g : ∀ i j, EntryWindow.run x i=EntryWindow.run x j → i=j := by
    intro i j f
    rw [CollatzResearch.entryRun,CollatzResearch.entryRun] at f
    exact free _ _ f
  obtain ⟨c,l,_⟩ := EntryWindow.unique g
    (SpinePort.first free v p.1 p.2) (SpinePort.first free r q.1 q.2)
  have m : d=e := by omega
  subst e
  exact ⟨by omega,rfl,v.2.symm.trans r.2⟩

/-- Only actual permanent omissions fund the simultaneous mass bound.
Here d,h stop immediately before the last edge into the spine. -/
theorem portBudget (x D b B m : Nat) (w t d h : Nat → Nat)
    (free : Free x) (port : ∀ j<m, Port x (w j) (t j))
    (limit : ∀ j<m, d j ≤ D)
    (labels : ∀ j<m, ∀ l<m, t j=t l → d j=d l → h j=h l → j=l) :
    bill (fun j => 3^(h j) * (size (d j) b B (w j,h j))^2) m ≤
      bill (fun i => FoldShell.live (b+i)*charge D (b+i)) B := by
  let f := fun j i => if key (d j) (b+i)=(w j,h j) then charge (d j) (b+i) else 0
  have a : bill (fun j => 3^(h j) * (size (d j) b B (w j,h j))^2) m ≤
      bill (fun j => bill (f j) B) m := by
    apply HubVariance.mono
    intro j _
    have u := triangular (d j) b B (w j,h j) 0 (fun _ _ _ => Nat.zero_le _)
    simpa only [Nat.mul_zero,Nat.zero_mul,Nat.add_zero] using u
  rw [TripleAverage.swap f] at a
  apply Nat.le_trans a
  apply HubVariance.mono
  intro i _
  let P := fun j => key (d j) (b+i)=(w j,h j)
  have u : ∀ j<m, ∀ l<m, P j → P l → j=l := by
    intro j hj l hl v r
    obtain ⟨c,g,z⟩ := disjoint free (port j hj) (port l hl) v r
    exact labels j hj l hl c g z
  have r := Nat.mul_le_mul_left (FoldShell.live (b+i)*charge D (b+i))
    (CollatzResearch.exclusiveBill P m u)
  rw [← TripleAverage.scale,Nat.mul_one] at r
  apply Nat.le_trans _ r
  apply HubVariance.mono
  intro j hj
  by_cases p : P j
  · have v : key (d j) (b+i)=(w j,h j) := p
    simp only [f,if_pos v,bit,if_pos p,portLive free (port j hj) v,Nat.one_mul,Nat.mul_one]
    exact chargeMono _ (limit j hj)
  · simp [f,show key (d j) (b+i)≠(w j,h j) from p]

theorem portPacking (x D b q m : Nat) (w t d h : Nat → Nat)
    (free : Free x) (port : ∀ j<m, Port x (w j) (t j))
    (limit : ∀ j<m, d j ≤ D)
    (labels : ∀ j<m, ∀ l<m, t j=t l → d j=d l → h j=h l → j=l) :
    2 * bill (fun j => 3^(h j) * (size (d j) b (q*2^D) (w j,h j))^2) m ≤
      q*((D+2)*4^D) := by
  rw [← WidePacking.longBudget D b q]
  apply Nat.mul_le_mul_left
  apply Nat.le_trans (portBudget x D b _ m w t d h free port limit labels)
  apply HubVariance.mono
  intro i _
  unfold FoldShell.live
  split <;> simp

end ClockProgress
