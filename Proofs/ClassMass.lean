import Proofs.WordClasses

namespace WordClasses
open WordCover HeightGain OddCharge CoverBudget
open Classical
def marked (d b B H : Nat) (k : Key) :=
  ∃ i ∈ members d b B k, Safe H (b+i)

theorem covered (d b B H x : Nat) :
    Covered (fun y => b≤y ∧ y<b+B) H d x ↔ marked d b B H (key d x) := by
  constructor
  · rintro ⟨y,⟨h,g⟩,e,s⟩
    have r : b+(y-b)=y := by omega
    exact ⟨y-b,(member _ _ _ _ _).mpr ⟨by omega,by rw [r]; exact ((same _ _ _).mp e).symm⟩,
      by rw [r]; exact s⟩
  · rintro ⟨i,h,s⟩
    obtain ⟨p,e⟩ := (member _ _ _ _ _).mp h
    exact ⟨b+i,⟨by omega,by omega⟩,(same _ _ _).mpr e.symm,s⟩

theorem coverageMass (d b B H : Nat) (w : Nat → Nat) :
    total (keys d b B) (fun k => bit (marked d b B H k) * mass d b B w k) =
    bill (fun i => bit (Covered (fun y => b≤y ∧ y<b+B) H d (b+i)) * w (b+i)) B := by
  rw [weighted d b B w (fun k => bit (marked d b B H k))]
  simp only [covered]

theorem uncoveredMass (d b B H : Nat) (w : Nat → Nat) :
    total (keys d b B) (fun k => bit (¬marked d b B H k) * mass d b B w k) =
    bill (fun i => bit (¬Covered (fun y => b≤y ∧ y<b+B) H d (b+i)) * w (b+i)) B := by
  rw [weighted d b B w (fun k => bit (¬marked d b B H k))]
  simp only [covered]

def energy (d b B : Nat) (w : Nat → Nat) :=
  total (keys d b B) (fun k => (mass d b B w k)^2)

noncomputable def pairs (b B : Nat) (w : Nat → Nat) (R : Nat → Nat → Prop) :=
  bill (fun i => bill (fun j => bit (R (b+i) (b+j)) * (w (b+i)*w (b+j))) B) B

/-- Ordered pairs, including the diagonal. -/
theorem squareSum (d b B : Nat) (w : Nat → Nat) :
    energy d b B w = pairs b B w (EqWord d) := by
  unfold energy pairs
  simp only [Nat.pow_two]
  rw [weighted d b B w (mass d b B w)]
  apply congrArg (fun f => bill f B)
  funext i
  rw [Nat.mul_comm,mass,← TripleAverage.scale]
  apply congrArg (fun f => bill f B)
  funext j
  by_cases e : key d (b+j) = key d (b+i)
  · simp [bit,same,e]
  · simp [bit,same,e,Ne.symm e]

theorem pairsSplit (b B : Nat) (w : Nat → Nat) (R S : Nat → Nat → Prop)
    (h : ∀ x y, R x y → S x y) :
    pairs b B w S = pairs b B w R + pairs b B w (fun x y => S x y ∧ ¬R x y) := by
  unfold pairs
  rw [← TripleAverage.add]
  apply congrArg (fun f => bill f B)
  funext i
  rw [← TripleAverage.add]
  apply congrArg (fun f => bill f B)
  funext j
  by_cases r : R (b+i) (b+j)
  · simp [bit,r,h _ _ r]
  · simp [bit,r]

theorem gain (d t b B : Nat) (w : Nat → Nat) (h : d ≤ t) :
    energy t b B w = energy d b B w +
      pairs b B w (fun x y => EqWord t x y ∧ ¬EqWord d x y) := by
  rw [squareSum,squareSum]
  exact pairsSplit _ _ _ _ _ (fun _ _ e => extend e h)

theorem diagonal (f : Nat → Nat) (B i : Nat) :
    bill (fun j => if j=i then f j else 0) B = if i<B then f i else 0 := by
  induction B with
  | zero => simp [bill]
  | succ n ih =>
    rw [bill,ih]
    by_cases h : n=i
    · subst i; simp
    · have a : i<n+1 ↔ i<n := by omega
      simp [h,a]

theorem initial (b B : Nat) (w : Nat → Nat) :
    energy 0 b B w = bill (fun i => (w (b+i))^2) B := by
  unfold energy
  simp only [Nat.pow_two]
  rw [weighted 0 b B w (mass 0 b B w)]
  have e (i : Nat) (h : i<B) : mass 0 b B w (key 0 (b+i)) = w (b+i) := by
    unfold mass
    simp only [key,CrossScale.run,Clock24.odds,Prod.mk.injEq,and_true,Nat.add_left_cancel_iff]
    exact (diagonal (fun j => w (b+j)) B i).trans (if_pos h)
  exact Nat.le_antisymm (HubVariance.mono _ _ _ (fun i h => by rw [e i h]; exact Nat.le_refl _))
    (HubVariance.mono _ _ _ (fun i h => by rw [e i h]; exact Nat.le_refl _))

theorem offDiagonal (d b B : Nat) (w : Nat → Nat) :
    energy d b B w = bill (fun i => (w (b+i))^2) B +
      pairs b B w (fun x y => EqWord d x y ∧ x ≠ y) := by
  rw [gain 0 d b B w (Nat.zero_le _),initial]
  simp only [show ∀ x y, EqWord 0 x y ↔ x=y from fun x y => by
    simp [EqWord,CrossScale.run,Clock24.odds],Ne]

theorem failureComplement (d b B : Nat) :
    energy d b B (fun _ => 1) + bill (fun i => failures d b B (b+i)) B = B^2 := by
  rw [squareSum]
  unfold pairs failures
  rw [← TripleAverage.add]
  have c (n a : Nat) : bill (fun _ => a) n = n*a := by
    induction n with
    | zero => simp [bill]
    | succ n ih => rw [bill,ih,Nat.succ_mul]
  have row (i : Nat) :
      bill (fun j => bit (EqWord d (b+i) (b+j)) * (1*1)) B +
      bill (fun j => bit (¬ EqWord d (b+i) (b+j))) B = B := by
    rw [← TripleAverage.add]
    have q (j : Nat) : bit (EqWord d (b+i) (b+j)) * (1*1) +
        bit (¬ EqWord d (b+i) (b+j)) = 1 := by
      by_cases e : EqWord d (b+i) (b+j) <;> simp [bit,e]
    simp only [q]
    rw [c,Nat.mul_one]
  simp only [row,c,Nat.pow_two]

example : energy 0 4 3 (fun _ => 1) = 3 := by decide
example : energy 5 4 3 (fun _ => 1) = 9 := by decide
example : energy 5 4 3 id = 225 := by decide
example : energy 8 4 0 id = 0 := by decide

theorem twice (a b : Nat) : 2*(a*b) ≤ a^2+b^2 := by
  have h (x y : Nat) (p : y≤x) : 2*(x*y) ≤ x^2+y^2 := by
    have t := Nat.mul_le_mul_right (x-y) p
    rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_comm y x] at t
    have := Nat.mul_le_mul_left x p
    have e := Nat.mul_le_mul_right y p
    simp only [Nat.pow_two]
    omega
  by_cases p : b≤a
  · exact h a b p
  · rw [Nat.mul_comm a b,Nat.add_comm]
    exact h b a (by omega)

theorem restrictedSquare (l : List Key) (P : Key → Prop) (f : Key → Nat) :
    (total l (fun k => bit (P k) * f k))^2 ≤
    total l (fun k => bit (P k)) * total l (fun k => bit (P k) * (f k)^2) := by
  let c := fun k => bit (P k)
  let u := fun k => c k * f k
  let e := fun k => c k * (f k)^2
  have row (a : Nat) (s : List Key) :
      2*(a*total s u) ≤ a^2*total s c + total s e := by
    induction s with
    | nil => simp [total]
    | cons k s ih =>
      simp only [total,Nat.mul_add] at ih ⊢
      have z : 2*(a*u k) ≤ a^2*c k + e k := by
        by_cases p : P k
        · simpa [u,c,e,bit,p] using twice a (f k)
        · simp [u,c,e,bit,p]
      omega
  have rows (s : List Key) :
      2*(total s u * total l u) ≤ total s e * total l c + total s c * total l e := by
    induction s with
    | nil => simp [total]
    | cons k s ih =>
      have z : 2*(u k * total l u) ≤ e k * total l c + c k * total l e := by
        by_cases p : P k
        · simpa only [show u k=f k by simp [u,c,bit,p],
            show e k=(f k)^2 by simp [e,c,bit,p],show c k=1 by simp [c,bit,p],
            Nat.one_mul] using row (f k) l
        · simp [show u k=0 by simp [u,c,bit,p],show e k=0 by simp [e,c,bit,p],
            show c k=0 by simp [c,bit,p]]
      simp only [total,Nat.add_mul,Nat.mul_add] at ih z ⊢
      omega
  have t := rows l
  rw [Nat.mul_comm (total l e)] at t
  change (total l u)^2 ≤ total l c * total l e
  rw [Nat.pow_two]
  omega

theorem uncoveredSquare (d b B H : Nat) (w : Nat → Nat) :
    (bill (fun i => bit (¬Covered (fun y => b≤y ∧ y<b+B) H d (b+i)) * w (b+i)) B)^2 ≤
    total (keys d b B) (fun k => bit (¬marked d b B H k)) *
    total (keys d b B) (fun k => bit (¬marked d b B H k) * (mass d b B w k)^2) := by
  rw [← uncoveredMass]
  exact restrictedSquare _ (fun k => ¬marked d b B H k) _

end WordClasses
