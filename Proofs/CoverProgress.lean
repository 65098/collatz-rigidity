import PackingEnergy
import Proofs.DensityBridge
import Proofs.ClockTransfer

namespace CoverProgress
open WordClasses WordCover FoldShell OddCharge Clock24 CrossScale
open Classical

/-- Reciprocal ternary weights, with common denominator 3^d.
In the standard shell, uniqueEndpoint prevents repeated endpoint charges. -/
noncomputable def support (N d b : Nat) :=
  total (keys d b (2^d)) (fun k => miss (2*N) k.1 * 3^(d-k.2))

theorem depth {d b B : Nat} {k : Key} (g : k ∈ keys d b B) : k.2≤d := by
  obtain ⟨i,_,rfl⟩ := (present _ _ _ _).mp g
  exact Competition.oddsBound _ _

theorem layerYoung (a b d s m : Nat) (v : s≤d) :
    2*a*b*3^d*m ≤ a*a*3^d*3^(d-s) + b*b*(3^s*m^2) := by
  have e : 3^d=3^s*3^(d-s) := by rw [← Nat.pow_add,Nat.add_sub_of_le v]
  apply Nat.le_of_mul_le_mul_left _ (show 0<3^s from Nat.pow_pos (by decide))
  have h := twice (a*3^d) (b*3^s*m)
  rw [Nat.pow_two,Nat.pow_two] at h
  rw [Nat.mul_add,Nat.pow_two m]
  have r : 3^s*(a*a*3^d*3^(d-s)) = (a*3^d)*(a*3^d) := by
    rw [e]; ac_rfl
  rw [r]
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans h
    (Nat.le_of_eq (by rw [show b*3^s*m*(b*3^s*m)=3^s*(b*b*(3^s*(m*m))) by ac_rfl])))

theorem mixedSquare (d : Nat) (l : List Key) (m w : Key → Nat)
    (bound : ∀ k ∈ l, k.2≤d) (bin : ∀ k, w k≤1) :
    let M := total l (fun k => w k * m k)
    let W := total l (fun k => w k * 3^(d-k.2))
    let E := total l (fun k => 3^k.2 * m k^2)
    3^d*M^2 ≤ W*E := by
  intro M W E
  have young (a b : Nat) : 2*a*b*3^d*M ≤ a*a*3^d*W + b*b*E := by
    unfold M W E
    induction l with
    | nil => simp [total]
    | cons k l ih =>
      have t := ih (fun j hj => bound j (by simp [hj]))
      have u := layerYoung a b d k.2 (m k) (bound k (by simp))
      rw [total,total,total,Nat.mul_add,Nat.mul_add (a*a*3^d),Nat.mul_add (b*b)]
      have := bin k
      rcases (show w k=0 ∨ w k=1 by omega) with e|e <;> simp only [e,Nat.zero_mul,Nat.mul_zero,Nat.one_mul] <;> omega
  by_cases p : 0<W
  · have r := young M W
    rw [show 2*M*W*3^d*M=2*(W*(3^d*M^2)) by rw [Nat.pow_two];ac_rfl,
        show M*M*3^d*W=W*(3^d*M^2) by rw [Nat.pow_two];ac_rfl,Nat.mul_assoc W W] at r
    apply Nat.le_of_mul_le_mul_left _ p
    omega
  · have r := young (E+1) 1
    rw [show W=0 by omega,Nat.mul_zero,Nat.one_mul,Nat.mul_one] at r
    by_cases t : M=0
    · simp [t]
    have h := Nat.le_mul_of_pos_right (2*(E+1)) (Nat.pow_pos (by decide : 0<3) : 0<3^d)
    have u := Nat.le_mul_of_pos_right (2*(E+1)*3^d) (show 0<M by omega)
    omega

theorem shellSquare (N d b : Nat) :
    2*3^d * MultiCover.tail N d b (2^d)^2 ≤ support N d b * ((d+2)*4^d) := by
  rw [endpointMass,Nat.mul_assoc]
  have h := mixedSquare d (keys d b (2^d)) (size d b (2^d))
    (fun k => miss (2*N) k.1) (fun _ p => depth p) (by intro k; dsimp only; unfold miss;split <;> omega)
  apply Nat.le_trans (Nat.mul_le_mul_left 2 h)
  rw [Nat.mul_left_comm]
  exact Nat.mul_le_mul_left _ (PackingEnergy.all d b)

theorem fromSupport (A N d b : Nat)
    (p : A^2 * support N d b * (d+2) < 2*3^d) :
    A * MultiCover.tail N d b (2^d) < 2^d := by
  apply Nat.lt_of_not_ge
  intro g
  have u := Nat.pow_le_pow_left g 2
  rw [Nat.pow_right_comm,show 2^2=4 by decide,Nat.mul_pow] at u
  have q := Nat.le_trans (Nat.mul_le_mul_left (2*3^d) u)
    (by rw [Nat.mul_left_comm];exact Nat.mul_le_mul_left (A^2) (shellSquare N d b))
  have r := Nat.mul_lt_mul_of_pos_right p (Nat.pow_pos (by decide : 0<4) : 0<4^d)
  rw [Nat.mul_assoc (A^2 * support N d b),Nat.mul_assoc (A^2)] at r
  exact Nat.not_lt_of_ge q r

theorem convergence
    (density : (∃ x, 0<x ∧ ¬GateTest.Converges x) →
      ∃ c N₀ : Nat, ∀ N≥N₀, N≤c*CollatzResearch.badPrefix N)
    (sparse : ∀ A L : Nat, ∃ d, L<d ∧ A^2 * support (2^d) d (2^d) * (d+2) < 2*3^d) :
    ∀ x, 0<x → GateTest.Converges x := by
  apply CollatzResearch.convergenceFromShells density
  intro A L
  obtain ⟨d,g,h⟩ := sparse A L
  exact ⟨2^d,d,Nat.lt_trans g Nat.lt_two_pow_self,fromSupport _ _ _ _ h⟩

/-- The integer additive remainder plus one spacing between consecutive sources. -/
def price (d x : Nat) := loss x d + 3^odds x d

theorem trimmedClass (d b n R : Nat) (k : Key) (L : Nat) (h : L≤R)
    (low : ∀ i<n, key d (b+i)=k → L≤loss (b+i) d) :
    3^k.2 * mass d b n (fun x => bit (price d x ≤ R)) k + L ≤ R := by
  induction n generalizing L with
  | zero => simpa [mass,bill] using h
  | succ n ih =>
    unfold mass
    rw [bill,Nat.mul_add]
    by_cases p : key d (b+n)=k ∧ price d (b+n) ≤ R
    · obtain ⟨e,t⟩ := p
      have v : odds (b+n) d=k.2 := congrArg Prod.snd e
      have g := low n (by omega) e
      rw [price,v] at t
      have r := ih (L+3^k.2) (by omega) (by
        intro i m f
        have a := PackingEnergy.gap d (b+i) (b+n) (by omega) (f.trans e.symm)
        rw [show odds (b+i) d=k.2 from congrArg Prod.snd f] at a
        omega)
      simp only [mass,bit] at r
      simp only [if_pos e,bit,if_pos (show price d (b+n)≤R by unfold price; rw [v];exact t),Nat.mul_one]
      omega
    · have r := ih L h (fun i m => low i (by omega))
      by_cases e : key d (b+n)=k
      · have t : ¬ price d (b+n) ≤ R := fun z => p ⟨e,z⟩
        simpa [e,bit,t,mass] using r
      · simpa [e,mass] using r

noncomputable def exceptions (d b R : Nat) :=
  bill (fun i => bit (R < price d (b+i))) (2^d)

theorem trimmed (N d b R : Nat) :
    3^d * MultiCover.tail N d b (2^d) ≤
    3^d * exceptions d b R + support N d b * R := by
  let good := fun x => bit (price d x ≤ R)
  let paid := fun k : Key => miss (2*N) k.1
  have q (l : List Key) (h : ∀ k ∈ l, k.2≤d) :
      3^d * total l (fun k => paid k * mass d b (2^d) good k) ≤
      total l (fun k => paid k * 3^(d-k.2)) * R := by
    induction l with
    | nil => simp [total]
    | cons k l ih =>
      rw [total,total,Nat.mul_add,Nat.add_mul]
      apply Nat.add_le_add _ (ih (fun j p => h j (by simp [p])))
      have u : 3^k.2 * mass d b (2^d) good k ≤ R :=
        trimmedClass d b (2^d) R k 0 (by omega) (fun _ _ _ => Nat.zero_le _)
      rw [show 3^d=3^(d-k.2)*3^k.2 by rw [← Nat.pow_add,Nat.sub_add_cancel (h k (by simp))]]
      exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.mul_le_mul_left (paid k * 3^(d-k.2)) u)
  have u := q (keys d b (2^d)) (fun _ p => depth p)
  rw [weighted d b (2^d) good paid] at u
  apply Nat.le_trans _ (Nat.add_le_add_left u _)
  rw [← Nat.mul_add]
  apply Nat.mul_le_mul_left
  unfold exceptions
  rw [← TripleAverage.add]
  apply HubVariance.mono
  intro i _
  have c : paid (key d (b+i)) ≤ 1 := by unfold paid miss;split <;> omega
  change paid (key d (b+i)) ≤ _
  by_cases t : price d (b+i) ≤ R
  · simp [good,bit,t,Nat.not_lt_of_ge t]
  · simpa [good,bit,t,Nat.lt_of_not_ge t] using c

def fee (x : Nat) : Nat → Nat
  | 0 => 1
  | d+1 => if run x d % 2=0 then 71*fee x d/100+1 else 123*fee x d/100+2

theorem squares (p : Nat) :
    p*p ≤ 2*((71*p/100+1)*(71*p/100+1)) ∧
    3*(p*p)+1 ≤ 2*((123*p/100+2)*(123*p/100+2)) := by
  have aux (a b : Nat) (g : a≤100*b) : a*a ≤ 10000*(b*b) := by
    have h := Nat.mul_le_mul g g
    rw [show 100*b*(100*b)=10000*(b*b) by rw [show 10000=100*100 by decide]; ac_rfl] at h
    exact h
  have l := aux (71*p) (71*p/100+1) (by omega)
  have r := aux (123*p+100) (123*p/100+2) (by omega)
  rw [show 71*p*(71*p)=5041*(p*p) by rw [show 5041=71*71 by decide];ac_rfl] at l
  rw [Nat.add_mul,Nat.mul_add,Nat.mul_add,
    show 123*p*(123*p)=15129*(p*p) by rw [show 15129=123*123 by decide];ac_rfl] at r
  omega

theorem feeDom (d x : Nat) : price d x ≤ 2^d*(fee x d*fee x d) := by
  induction d with
  | zero => simp [price,fee,loss,top,base,run,odds]
  | succ d ih =>
    have h := squares (fee x d)
    rw [Nat.pow_succ,fee,Nat.mul_assoc]
    rcases (show run x d%2=0 ∨ run x d%2=1 by omega) with e|e
    · simp only [e,if_true]
      apply Nat.le_trans _ (Nat.mul_le_mul_left _ h.1)
      simpa [price,exactLoss,odds,e] using ih
    · simp only [e,if_neg (by decide : (1:Nat)≠0)]
      apply Nat.le_trans _ (Nat.mul_le_mul_left _ h.2)
      rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm (2^d) 3]
      unfold price at ih ⊢
      rw [exactLoss,odds,e,if_neg (by decide : (1:Nat)≠0),Nat.pow_succ]
      omega

theorem feeShift (d x : Nat) : fee (x+2^d) d=fee x d := by
  have f (i : Nat) (p : i≤d) : fee (x+2^d) i=fee x i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have a := DeepFork.shadow x (2^(d-i)) i
      rw [← Nat.pow_add,Nat.add_sub_of_le (by omega : i≤d)] at a
      rw [fee,fee,ih (by omega),a.2]
      have e : 2^(d-i)=2^(d-i-1)*2 := by rw [← Nat.pow_succ,show (d-i-1).succ=d-i by omega]
      rw [e,← Nat.mul_assoc,show (run x i+3^odds x i*2^(d-i-1)*2)%2=run x i%2 by omega]
  exact f d (by omega)

theorem feePair (d x : Nat) :
    100*(fee x (d+1)+fee (x+2^d) (d+1)) ≤ 194*fee x d + 300 := by
  have z := DeepFork.shadow x 1 d
  simp only [Nat.mul_one] at z
  have p : 3^odds x d%2=1 := by
    generalize odds x d = j
    induction j with
    | zero => decide
    | succ j ih => rw [Nat.pow_succ];omega
  rw [fee,fee,feeShift,z.2]
  split <;> split <;> omega

theorem feeBudget (d b : Nat) :
    bill (fun i => fee (b+i) d) (2^d) ≤ 50*2^d := by
  induction d with
  | zero => simp [bill,fee]
  | succ d ih =>
    have q (m : Nat) :
        100*bill (fun i => fee (b+i) (d+1)+fee (b+(i+2^d)) (d+1)) m ≤
        194*bill (fun i => fee (b+i) d) m + 300*m := by
      induction m with
      | zero => simp [bill]
      | succ m h =>
        rw [bill,bill,← Nat.add_assoc b m]
        have := feePair d (b+m)
        omega
    rw [Nat.pow_succ,Nat.mul_comm (2^d) 2,SeedMass.parts]
    have := q (2^d)
    omega

theorem exceptionalTail (d b A : Nat) :
    A * exceptions d b (2^d*(A*A)) ≤ 50*2^d := by
  unfold exceptions
  rw [← TripleAverage.scale]
  apply Nat.le_trans _ (feeBudget d b)
  apply HubVariance.mono
  intro i _
  by_cases h : 2^d*(A*A)<price d (b+i)
  · have r : A≤fee (b+i) d := by
      apply Nat.le_of_not_lt
      intro t
      have p := Nat.le_of_lt t
      exact Nat.not_lt_of_ge (Nat.le_trans (feeDom d (b+i))
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul p p))) h
    simp [bit,h,r]
  · simp [bit,h]

theorem uniform (N d b A : Nat) :
    A * 3^d * MultiCover.tail N d b (2^d) ≤
    (50*3^d + A^3 * support N d b) * 2^d := by
  have h := Nat.mul_le_mul_left A (trimmed N d b (2^d*(A*A)))
  rw [Nat.mul_add] at h
  rw [Nat.mul_assoc,Nat.add_mul]
  apply Nat.le_trans h
  apply Nat.add_le_add
  · rw [Nat.mul_left_comm A (3^d),Nat.mul_comm 50,Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (exceptionalTail d b A)
  · exact Nat.le_of_eq (by rw [Nat.pow_succ,Nat.pow_two];ac_rfl)

end CoverProgress
