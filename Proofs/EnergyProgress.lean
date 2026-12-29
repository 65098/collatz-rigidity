import Proofs.TableConstruction
import Proofs.ClockTransfer

/-!
A common denominator across dyadic heights.  The endpoint sums run through
the full ternary bands, so no hypothesis on the distribution of odd steps
or a chosen spine is needed.
-/
namespace EnergyProgress
open CrossScale Clock24 WordCover HeightGain OddCharge HeightPool
open Classical

noncomputable def residual (d : Nat) := MultiCover.tail (2^d) d (2^d) (2^d)
noncomputable def pooled (lo D : Nat) :=
  pool (fun i => if lo≤i+1 then residual (i+1) else 0) D
def start (k : Nat) := 3*3^k
noncomputable def bandMass (lo D k : Nat) :=
  FoldShell.sum (fun z => weight z lo D) (start k) (2*start k)
noncomputable def bad (lo k : Nat) :=
  FoldShell.sum (fun z => bit (¬Safe (2^(lo+1)) z)) (start k) (2*start k)

theorem endpoint (d i D : Nat) (p : i<2^d) (q : d≤D) :
    0 < run (2^d+i) d ∧ run (2^d+i) d < start D := by
  have t : TernaryBand.Shell d (2^d+i) := by unfold TernaryBand.Shell; omega
  obtain ⟨a,b⟩ := TernaryBand.band t
  have h := Competition.oddsBound (2^d+i) d
  refine ⟨Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) a, Nat.lt_of_lt_of_le b ?_⟩
  unfold start
  rw [Nat.mul_comm,← Nat.pow_succ]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem grouped (d D : Nat) (h : d≤D) :
    bill (fun z => if ¬Safe (2^(d+1)) z then mult z d else 0) (start D) =
      residual d := by
  let f := fun z i => if z=run (2^d+i) d then FoldShell.miss (2^(d+1)) z else 0
  have g (z : Nat) :
      (if ¬Safe (2^(d+1)) z then mult z d else 0) = bill (f z) (2^d) := by
    by_cases a : Safe (2^(d+1)) z
    · simp [a,f,FoldShell.miss,Competition.empty]
    · rw [if_pos a,mult]
      apply Competition.sumEq
      intro i _
      simp [bit,f,FoldShell.miss,a,eq_comm]
  simp only [g]
  rw [TripleAverage.swap f,residual,MultiCover.tail]
  apply Competition.sumEq
  intro i p
  unfold f
  rw [Competition.single _ _ (FoldShell.miss _),if_pos (endpoint d i D p h).2,
    Nat.pow_succ,Nat.mul_comm (2^d) 2]

theorem poolGrouped (lo r D : Nat) (q : r≤D) :
    bill (fun z => weight z lo r) (start D) = pooled lo r := by
  induction r with
  | zero => simp [weight,pool,pooled,Competition.empty]
  | succ r ih =>
    have eq (z : Nat) : weight z lo (r+1) = 2*weight z lo r +
        (if lo≤r+1 ∧ ¬Safe (2^(r+2)) z then mult z (r+1) else 0) := by
      rw [weight,pool]; rfl
    simp only [eq,TripleAverage.add,TripleAverage.scale]
    rw [ih (by omega)]
    unfold pooled
    rw [pool]
    by_cases p : lo≤r+1
    · simp only [p,true_and,if_true,grouped (r+1) D q]
    · simp [p,Competition.empty]

theorem tiny (lo D : Nat) :
    bill (fun z => weight z lo D) 3 = 0 := by
  have h (z : Nat) (hz : z<3) : weight z lo D = 0 := by
    induction D with
    | zero => rfl
    | succ d ih =>
      unfold weight at *
      rw [pool,ih]
      by_cases a : z=0
      · subst z
        have e : mult 0 (d+1) = 0 := by
          unfold mult
          refine Eq.trans ?_ (Competition.empty (2^(d+1)))
          apply Competition.sumEq
          intro i hi
          have u := (endpoint (d+1) i (d+1) hi (Nat.le_refl _)).1
          simp [bit,Nat.ne_of_gt u]
        simp [e]
      · have t : 2≤2^(d+2) := Nat.le_trans (by decide : 2≤2^2)
          (Nat.pow_le_pow_right (by decide) (by omega))
        have s : Safe (2^(d+2)) z := by
          by_cases e : z=1
          · subst z;exact ⟨0,rfl,fun i p => by rw [show i=0 by omega,run];omega⟩
          rw [show z=2 by omega]
          exact ⟨1,by decide,fun i p => by
            rcases (show i=0 ∨ i=1 by omega) with u|u
            · rw [u,run];omega
            · rw [u,show run 2 1=1 by decide];omega⟩
        simp [s]
  exact (Competition.sumEq h).trans (Competition.empty 3)

theorem bands (lo D : Nat) : pooled lo D = bill (bandMass lo D) D := by
  have g (k : Nat) : bill (fun z => weight z lo D) (start k) =
      bill (bandMass lo D) k := by
    induction k with
    | zero => exact tiny lo D
    | succ k ih =>
      have a := FoldShell.join (fun z => weight z lo D) 0 (start k) (2*start k)
      simp only [FoldShell.sum,Nat.zero_add] at a
      rw [show start (k+1)=start k+2*start k by unfold start;rw [Nat.pow_succ];omega,
        a,ih,bill]
      rfl
  rw [← poolGrouped lo D D (Nat.le_refl _),g]


/-- Energy of the profile of missed endpoints, one coordinate per ternary band. -/
theorem profile (lo D : Nat) :
    9*7^D*pooled lo D ^ 2 ≤
    D*(40*4^D*bill (fun k => 7^(D-k)*3^k*bad lo k) D) := by
  have u := JointEnergy.subsetMass D (bandMass lo D) (bandMass lo D) (fun _ => 1)
    (fun i _ => by simp) (fun i _ => Nat.le_refl _)
  have ones (d : Nat) : bill (fun _ => 1) d = d := by
    induction d with
    | zero => rfl
    | succ d ih => rw [bill,ih]
  rw [ones] at u
  rw [bands,Nat.pow_two]
  apply Nat.le_trans (Nat.mul_le_mul_left _ u)
  rw [Nat.mul_left_comm]
  apply Nat.mul_le_mul_left
  unfold TernaryEnergy.E
  rw [← TripleAverage.scale,← TripleAverage.scale]
  apply HubVariance.mono
  intro k hk
  have r : 9*7^k*(bandMass lo D k)^2 ≤ 40*bad lo k*4^D*3^k :=
    Competition.absolutePool k D lo
  have v := Nat.mul_le_mul_left (7^(D-k)) r
  unfold TernaryEnergy.sq
  rw [Nat.pow_two] at v
  rw [show 7^(D-k)*(9*7^k*(bandMass lo D k*bandMass lo D k)) =
        9*(7^(D-k)*7^k)*(bandMass lo D k*bandMass lo D k) by ac_rfl,
      ← Nat.pow_add,Nat.sub_add_cancel (Nat.le_of_lt hk)] at v
  exact Nat.le_trans v (Nat.le_of_eq (by ac_rfl))

/-- No distributional assumption. A large pooled tail forces a large
    unsafe endpoint population in at least one *single* ternary band. -/
theorem obstruction (lo D : Nat) (p : 0<D) :
    ∃ k<D, 9*7^k*pooled lo D ^ 2 ≤ 40*D^2*4^D*3^k*bad lo k := by
  obtain ⟨k,hk,m⟩ := TripleAverage.peak (bandMass lo D) D p
  refine ⟨k,hk,?_⟩
  rw [bands]
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left m 2))
  rw [Nat.mul_pow,Nat.mul_left_comm]
  have r : 9*7^k*(bandMass lo D k)^2 ≤ 40*bad lo k*4^D*3^k :=
    Competition.absolutePool k D lo
  exact Nat.le_trans (Nat.mul_le_mul_left _ r) (Nat.le_of_eq (by ac_rfl))

/-- The one-height specialization has only the endpoint cutoff at 2^(D+1). -/
theorem oneHeight (D : Nat) (p : 0<D) :
    ∃ k<D, 9*7^k*(MultiCover.tail (2^D) D (2^D) (2^D))^2 ≤
      40*D^2*4^D*3^k*bad D k := by
  have z (n : Nat) (q : n<D) : pooled D n = 0 := by
    unfold pooled
    induction n with
    | zero => rfl
    | succ n ih => rw [pool,ih (by omega),if_neg (by omega)]
  have r : pooled D D = residual D := by
    cases D with
    | zero => omega
    | succ d =>
      have e := z d (by omega)
      unfold pooled at *
      rw [pool,e,if_pos (Nat.le_refl _),Nat.mul_zero,Nat.zero_add]
  have t := obstruction D D p
  rw [r] at t
  exact t


theorem pooledLower (A lo D : Nat)
    (h : ∀ d, 0<d → lo≤d → d≤D → 2^d ≤ A*residual d) :
    (D-lo)*2^D ≤ A*pooled lo D := by
  induction D with
  | zero => simp
  | succ d ih =>
    have u := ih (fun j p q g => h j p q (by omega))
    by_cases a : lo≤d
    · have t := h (d+1) (by omega) (by omega) (Nat.le_refl _)
      unfold pooled at *
      rw [pool,if_pos (by omega),Nat.mul_add,Nat.mul_left_comm A 2]
      rw [show d+1-lo=d-lo+1 by omega,Nat.succ_mul,Nat.pow_succ,
        ← Nat.mul_assoc] 
      rw [Nat.pow_succ] at t
      omega
    · rw [show d+1-lo=0 by omega,Nat.zero_mul]; exact Nat.zero_le _

/-- If all heights lo through 2*lo have a residual fraction at least 1/A,
one band needs a population of order (7/3)^k / A², with no depth loss. -/
theorem persistent (A lo : Nat) (p : 0<lo)
    (h : ∀ d, lo≤d → d≤2*lo → 2^d ≤ A*residual d) :
    ∃ k<2*lo, 9*7^k ≤ 160*A^2*3^k*bad lo k := by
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

end EnergyProgress
