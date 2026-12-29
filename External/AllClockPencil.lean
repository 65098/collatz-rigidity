import StripFamily
import JointClock

namespace AllClockPencil
open StripFiber StripLines StripClock IslandLadderLog GuardClockReuse
open ScaleMatching ScaleFloor GateTest StripMesh GuardClockBands GuardClockMeshCut
open Clock24 StripClockCost IslandPortCharge IslandPortPhase

def debit (h : ℕ) := span h+1+8*(h.log2+1)

/-- The clocks and counts refer to the same source as the line parameters. -/
def Locked (h n : ℕ) (T : Finset (ℕ × ℕ)) :=
  ∃ t ∈ palette h, ∃ a : ℝ, 1/2 ≤ a ∧ a ≤ 2 ∧ ∃ I J A B : ℕ,
    ∀ p ∈ T, ∃ x, x<2*2^h ∧ keep h x ∧ I≤6*h ∧ J≤6*h ∧
      Cell h (step h) (h-(n+step h)) ((h-n).sqrt^2) 0 p.1 I x ∧
      Cell h (step h) (h-(n+step h)) ((h-n).sqrt^2) 1 p.2 J x ∧
      I+span h=t.1+J ∧
      (scale (h-n) x I ≤ scale (h-n) (x+1) J ↔ t.2.1=1) ∧
      a=factor (h-n) x I J ∧
      (t.2.2:ℝ)≤p.2-a*p.1+(6*step h+2:ℝ) ∧
      (p.2:ℝ)-a*p.1+(6*step h+2:ℝ)<t.2.2+1 ∧
      odds x I=A ∧ odds (x+1) J=B

theorem shared {h n : ℕ} {T : Finset (ℕ × ℕ)} (g : Locked h n T) : JointClock.Shared h T := by
  obtain ⟨_,_,_,_,_,I,J,A,B,f⟩ := g
  refine ⟨I,J,A,B,fun p o => ?_⟩
  obtain ⟨x,r,k,_,_,u,v,_,_,_,_,_,q⟩ := f p o
  exact ⟨x,r,k,u.2.2.2,v.2.2.2,q⟩

theorem large {h n : ℕ} {M : Finset (ℕ × ℕ)}
    (l : 2^128≤h) (p : Fits h n) (m : Matching h n M)
    (v : 1/((h:ℝ)+1)^2 < charge h n M.card) :
    ∃ T ⊆ M, Pencil h n T ∧ Locked h n T ∧ 2^n < 2^(debit h)*T.card := by
  have b := StripFamily.size p v
  obtain ⟨S,g,s,q⟩ := StripLines.select p m
  have big := b.trans_le (Nat.mul_le_mul_left _ q)
  have j : S.Nonempty := by by_contra! e; simp [e] at big
  obtain ⟨C,i,o,t,mt,a,lo,hi,I,F⟩ := FixedClock.extract p s j
  have bigger := big.trans_le (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ o))
  have ne : C.Nonempty := by by_contra! e; simp [e] at bigger
  have aligned : Aligned h n C :=
    ⟨⟨fun x y => s.1.1 x (i y),s.1.2.1.mono i,s.1.2.2.mono i⟩,
     fun x y z w => s.2.1 x (i y) z (i w),t,mt,a,lo,hi,fun x y => FixedClock.onLine (F x y)⟩
  obtain ⟨T,f,k,r⟩ := StripFiber.extract p ne aligned
  refine ⟨T,f.trans (i.trans g),k,?_,?_⟩
  · obtain ⟨e,me⟩ := ne
    obtain ⟨y,J,_,_,_,_,u,w,d,_⟩ := F e me
    refine ⟨t,mt,a,lo,hi,I,J,odds y I,odds (y+1) J,fun z hz => ?_⟩
    obtain ⟨x,j',c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11⟩ := F z (f hz)
    have eq : j'=J := by omega
    subst j'
    exact ⟨x,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,
      JointClock.unique c5.2.2.1 u.2.2.1,JointClock.unique c6.2.2.1 w.2.2.1⟩
  · have c := StripSpan.small l
    have z : lossFactor h ≤ (h+1)^2 := by
      unfold lossFactor;rw [pow_two];apply Nat.mul_le_mul <;> omega
    have w : (6*step h+2)*span h*2*(h+1)^2*lossFactor h * span h ≤ 2^(8*(h.log2+1)) := by
      have x := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (by omega : 6*step h+2≤h+1) (by omega : span h≤h+1))
          (by omega : 2≤h+1)) (le_refl ((h+1)^2))
      apply (Nat.mul_le_mul (Nat.mul_le_mul x z) (show span h≤h+1 by omega)).trans
      rw [show (h+1)*(h+1)*(h+1)*(h+1)^2*(h+1)^2*(h+1)=(h+1)^8 by ring,
        mul_comm 8,pow_mul]
      exact Nat.pow_le_pow_left (Nat.lt_log2_self (n:=h)) 8
    have y := bigger.trans_le (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (Nat.mul_le_mul_left _ r)))
    unfold debit
    rw [add_comm (span h+1),pow_add 2 (8*(h.log2+1))]
    simp only [← mul_assoc] at y ⊢
    exact y.trans_le (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ w))

theorem halfSize {h : ℕ} (l : 2^128≤h) : debit h+h/3≤h/2 := by
  have a := StripSpan.small l
  unfold step at a
  unfold debit
  omega

theorem forced (bad : ∃ x, 0<x ∧ ¬Converges x) :
    ∃ δ : ℝ, 0<δ ∧ ∃ K : ℕ, ∀ k≥K, Good k → ∃ S : Finset ℕ, S⊆zone k ∧
      δ≤costOf S ∧ δ*k.sqrt≤S.card ∧ ∀ h∈S,
      (∀ n, Fits h n → ∃ T, Pencil h n T ∧ Locked h n T ∧ 2^n<2^(debit h)*T.card) ∧
      ∃ T, Pencil h (h/2) T ∧ Locked h (h/2) T ∧ 2^(h/3)<T.card := by
  obtain ⟨δ,p,w⟩ := ScaleFloor.forced bad
  have paid : Summable (fun h : ℕ => 1/((h:ℝ)+1)^2) := by
    simpa using (summable_nat_add_iff 1).mpr
      (Real.summable_one_div_nat_pow.mpr (by decide : 1<(2:ℕ)))
  obtain ⟨K,j⟩ := w _ (fun _ => by positivity) paid
  refine ⟨δ,p,K+2^128,fun k b m => ?_⟩
  obtain ⟨S,q,e,u,f⟩ := j k (by omega) m
  refine ⟨S,q,e,u,fun h l => ?_⟩
  have x := (Finset.mem_Ico.mp (q l)).1
  have c : 2^128≤h := by omega
  have g (n : ℕ) (t : Fits h n) : ∃ T, Pencil h n T ∧ Locked h n T ∧ 2^n<2^(debit h)*T.card := by
    obtain ⟨M,r,o⟩ := (f h l).2 n t
    obtain ⟨T,_,a,jv,v⟩ := large c t r o
    exact ⟨T,a,jv,v⟩
  obtain ⟨T,y,jy,z⟩ := g _ (StripSpan.half c).1
  refine ⟨g,T,y,jy,Nat.lt_of_mul_lt_mul_left (a:=2^debit h) ?_⟩
  rw [← pow_add]
  exact (Nat.pow_le_pow_right (by decide : 0<2) (halfSize c)).trans_lt z

open Lean in
run_cmd do
  for (n,deps) in #[
      (`AllClockPencil.shared, #[`AllClockPencil.Locked]),
      (`AllClockPencil.halfSize, #[`StripSpan.small]),
      (`AllClockPencil.large, #[`StripFamily.size, `StripLines.select, `FixedClock.extract,
        `StripFiber.extract, `JointClock.unique]),
      (`AllClockPencil.forced, #[`ScaleFloor.forced, `AllClockPencil.large, `AllClockPencil.halfSize])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end AllClockPencil
