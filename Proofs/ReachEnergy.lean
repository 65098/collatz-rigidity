import PackingEnergy
import Proofs.EnergyProgress
import Proofs.PoolBridge

namespace ReachEnergy
open CrossScale Clock24 WordCover HeightGain OddCharge HeightPool EnergyProgress
open TernaryEnergy TripleAverage Competition
open Classical

/-- The unsafe test must hold at the height of the actual hit, not just
at the minimum height of the entire window. -/
def Reached (lo D z : Nat) :=
  ∃ d, 0<d ∧ lo≤d ∧ d≤D ∧ ¬Safe (2^(d+1)) z ∧
    ∃ i<2^d, run (2^d+i) d=z

noncomputable def support (lo D k : Nat) :=
  FoldShell.sum (fun z => bit (Reached lo D z)) (start k) (2*start k)

theorem positiveMult (z d : Nat) :
    0<mult z d ↔ ∃ i<2^d, run (2^d+i) d=z := by
  unfold mult
  generalize 2^d = n
  suffices ∀ m, 0<bill (fun i => bit (run (n+i) d=z)) m ↔ ∃ i<m, run (n+i) d=z from this n
  intro m
  induction m with
  | zero => simp [bill]
  | succ m ih =>
    rw [bill]
    by_cases e : run (n+m) d=z
    · exact ⟨fun _ => ⟨m,by omega,e⟩,fun _ => by simp [bit,e]⟩
    · rw [show bit (run (n+m) d=z)=0 by simp [bit,e],Nat.add_zero,ih]
      constructor
      · rintro ⟨i,g,p⟩; exact ⟨i,by omega,p⟩
      · rintro ⟨i,g,p⟩
        exact ⟨i,by by_cases h : i=m; subst i; contradiction;omega,p⟩

theorem exactSupport (lo D z : Nat) : 0<weight z lo D ↔ Reached lo D z := by
  unfold weight Reached
  induction D with
  | zero => simp [pool]; intro x h _ e;omega
  | succ D ih =>
    have sum (x y : Nat) : 0<2*x+y ↔ 0<x ∨ 0<y := by omega
    rw [pool,sum,ih]
    constructor
    · rintro (⟨d,h,l,r,g,m⟩|p)
      · exact ⟨d,h,l,by omega,g,m⟩
      · split at p
        · rename_i t
          exact ⟨D+1,by omega,t.1,by omega,t.2,(positiveMult _ _).mp p⟩
        · omega
    · rintro ⟨d,h,l,r,g,m⟩
      by_cases u : d=D+1
      · subst d; right
        rw [if_pos ⟨l,g⟩]
        exact (positiveMult _ _).mpr m
      · exact Or.inl ⟨d,h,l,by omega,g,m⟩

theorem smaller (lo D k : Nat) : support lo D k ≤ bad lo k := by
  apply HubVariance.mono
  intro i _
  by_cases p : Reached lo D (start k+i)
  · obtain ⟨d,_,a,_,h,_⟩ := p
    have g := JointEnergy.gate _ lo d a h
    simp [bit,g]
    split <;> omega
  · simp [bit,p]

theorem scaled (lo D k C : Nat) (F : Nat → Nat → Nat) (h : PositiveTables F C k) :
    7^k*((C*bandMass lo D k)*(C*bandMass lo D k)) ≤
      (8*support lo D k*(2^D*2^D))*(3^k*E (F 1) 3) := by
  let n := start k
  have p : 1<n := by have := Nat.pow_pos (by decide : 0<3) (n:=k);unfold n start;omega
  let f := fun z => 2^D*F (k+1) z
  have per : Per n f := by intro i;unfold f n start;rw [(h.layers k (by omega)).1]
  have u : (C*bandMass lo D k)*(C*bandMass lo D k) ≤ 8*support lo D k*E f n := by
    unfold bandMass support FoldShell.sum
    rw [← TripleAverage.scale]
    apply JointEnergy.joint per
    · intro i hi
      let z := n+i
      change C * weight z lo D ≤ bit (Reached lo D z) * (2*f z)
      by_cases a : Reached lo D z
      · have b : TernaryBand.Band (k+1) z := by
          unfold TernaryBand.Band z n start
          rw [Nat.pow_succ,Nat.pow_succ]
          unfold n start at hi
          omega
        have t := HeightPool.poolBound F C k D z b h.recurrence
        have bnd := HeightPool.cap z lo D (by unfold z;omega)
        have g : weight z lo D ≤ 2 * pool (fresh z) D := by
          unfold bit at bnd
          split at bnd <;> omega
        rw [bit,if_pos a,Nat.one_mul]
        apply Nat.le_trans (Nat.mul_le_mul_left _ g)
        rw [Nat.mul_left_comm]
        exact Nat.mul_le_mul_left 2 t
      · have g := mt (exactSupport lo D z).mp a
        simp [show weight z lo D=0 by omega]
    · intro i _; simp only [bit];split <;> omega
  have g : E f n=2^D*2^D*E (F (k+1)) n := by
    unfold E
    rw [← TripleAverage.scale]
    apply sumEq
    intro i _
    unfold sq f
    ac_rfl
  rw [g] at u
  apply Nat.le_trans (Nat.mul_le_mul_left _ u)
  rw [← Nat.mul_assoc (8*support lo D k),Nat.mul_left_comm (7^k)]
  exact Nat.mul_le_mul_left _ (tableEnergy F C k h.recurrence h.layers)

theorem energy (lo D k : Nat) :
    9*7^k*bandMass lo D k ^ 2 ≤ 40*support lo D k*4^D*3^k := by
  obtain ⟨C,F,h⟩ := positiveExists k
  obtain ⟨p,c,e⟩ := initialScale h
  have r := scaled lo D k C F h
  rw [c,e] at r
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos p p)
  rw [show 9=3*3 by decide,show 40=8*5 by decide,show 4=2*2 by decide,
    Nat.mul_pow,Nat.pow_two (bandMass lo D k)]
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans r (Nat.le_of_eq (by ac_rfl)))

theorem lastHit (lo D z : Nat) (h : Reached lo D z) :
    0<mult z D := by
  obtain ⟨d,_,_,p,_,v⟩ := h
  have e := (positiveMult z d).mpr v
  clear v
  induction D with
  | zero => omega
  | succ D ih =>
    by_cases r : d=D+1
    · rw [← r]; exact e
    · have := ih (by omega)
      rw [doubling]; omega

theorem lastBound (lo D k : Nat) :
    support lo D k ≤
    bill (fun i => bit (odds (2^D+i) D=k+1)) (2^D) := by
  let n := start k
  have u : support lo D k ≤ bill (fun j => mult (n+j) D) (2*n) := by
    apply HubVariance.mono
    intro j _
    by_cases e : Reached lo D (n+j)
    · change bit (Reached lo D (n+j)) ≤ mult (n+j) D
      rw [bit,if_pos e]
      exact lastHit _ _ _ e
    · change bit (Reached lo D (n+j)) ≤ mult (n+j) D
      simp [bit,e]
  apply Nat.le_trans u
  unfold mult
  rw [TripleAverage.swap (fun j i => bit (run (2^D+i) D=n+j))]
  apply HubVariance.mono
  intro i hi
  let y := 2^D+i
  have b := TernaryBand.band (show TernaryBand.Shell D y by unfold TernaryBand.Shell y;omega)
  let f := fun j => bit (run y D=n+j)
  have e : bill f (2*n) = if run y D-n<2*n then f (run y D-n) else 0 := by
    rw [← Competition.single (2*n) (run y D-n) f]
    apply sumEq
    intro j _
    by_cases p : run y D=n+j
    · rw [if_pos (by omega)]
    · simp [f,bit,p]
  change bill f (2*n) ≤ bit (odds y D=k+1)
  rw [e]
  split
  · rename_i r
    by_cases v : run y D=n+(run y D-n)
    · have q : TernaryBand.Band (k+1) (run y D) := by
        unfold TernaryBand.Band
        rw [Nat.pow_succ,Nat.pow_succ]
        unfold n start at r v
        omega
      unfold f;rw [bit,if_pos v,TernaryBand.unique b q,bit,if_pos rfl];omega
    · simp [f,bit,v]
  · exact Nat.zero_le _

theorem impossible (lo D k : Nat) (p : D≤k) : support lo D k=0 := by
  have e : (fun i => bit (odds (2^D+i) D=k+1)) = fun _ => 0 := by
    funext i
    have := oddsBound (2^D+i) D
    simp [bit,show odds (2^D+i) D≠k+1 by omega]
  have g := lastBound lo D k
  rw [e,Competition.empty] at g
  omega

theorem obstruction (lo D : Nat) (p : 0<D) :
    ∃ k<D, 9*7^k*pooled lo D ^ 2 ≤ 40*D^2*4^D*3^k*support lo D k := by
  obtain ⟨k,hk,m⟩ := TripleAverage.peak (bandMass lo D) D p
  refine ⟨k,hk,?_⟩
  rw [bands]
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left m 2))
  rw [Nat.mul_pow,Nat.mul_left_comm]
  have r : 9*7^k*(bandMass lo D k)^2 ≤ 40*support lo D k*4^D*3^k :=
    energy lo D k
  exact Nat.le_trans (Nat.mul_le_mul_left _ r) (Nat.le_of_eq (by ac_rfl))

theorem persistent (A lo : Nat) (p : 0<lo)
    (h : ∀ d, lo≤d → d≤2*lo → 2^d ≤ A*residual d) :
    ∃ k<2*lo, 9*7^k ≤ 160*A^2*3^k*support lo (2*lo) k := by
  obtain ⟨k,hk,g⟩ := obstruction lo (2*lo) (by omega)
  have t := pooledLower A lo (2*lo) (fun d _ => h d)
  rw [show 2*lo-lo=lo by omega] at t
  refine ⟨k,hk,?_⟩
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (Nat.mul_pos p
    (Nat.pow_pos (by decide : 0<2) : 0<2^(2*lo))) : 0<(lo*2^(2*lo))^2)
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left t 2))
  rw [Nat.mul_pow A,Nat.mul_left_comm]
  apply Nat.le_trans (Nat.mul_le_mul_left _ g)
  apply Nat.le_of_eq
  have e : (2^(2*lo))^2=4^(2*lo) := by
    rw [← Nat.pow_mul,Nat.mul_comm (2*lo) 2,Nat.pow_mul,show 2^2=4 by decide]
  rw [Nat.mul_pow lo,e,Nat.mul_pow 2 lo,show 2^2=4 by decide,show 160=40*4 by decide]
  ac_rfl

/-- An independent high-band ceiling from the charge budget on the final shell. -/
theorem highBand (lo D k : Nat) :
    2*3^(k+1)*support lo D k ≤ (D+2)*4^D := by
  apply Nat.le_trans (Nat.mul_le_mul_left _ (lastBound lo D k))
  rw [← PackingEnergy.budget D (2^D),Nat.mul_assoc 2]
  apply Nat.mul_le_mul_left
  rw [← TripleAverage.scale]
  apply HubVariance.mono
  intro i _
  by_cases p : odds (2^D+i) D=k+1
  · simp [bit,p,PackingEnergy.charge]
  · simp [bit,p]

end ReachEnergy
