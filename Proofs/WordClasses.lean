import CoverBudget

namespace WordClasses
open CrossScale Clock24 WordCover OddCharge HeightGain
abbrev Key := Nat × Nat
def key (d x : Nat) : Key := (run x d, odds x d)

theorem same (d x y : Nat) : EqWord d x y ↔ key d x = key d y := by
  simp [EqWord,key]

theorem equiv (d : Nat) : Equivalence (EqWord d) where
  refl x := (same d x x).mpr rfl
  symm h := (same _ _ _).mpr ((same _ _ _).mp h).symm
  trans h g := (same _ _ _).mpr (((same _ _ _).mp h).trans ((same _ _ _).mp g))

def intervalSetoid (d b B : Nat) : Setoid (Fin B) where
  r i j := EqWord d (b+i.val) (b+j.val)
  iseqv := ⟨fun _ => (equiv d).refl _, fun h => (equiv d).symm h,
    fun h g => (equiv d).trans h g⟩

def keys (d b : Nat) : Nat → List Key
  | 0 => []
  | n+1 => let k := key d (b+n)
           let l := keys d b n
           if k ∈ l then l else k :: l

theorem distinct (d b B : Nat) : (keys d b B).Nodup := by
  induction B with
  | zero => simp [keys]
  | succ n ih =>
    simp only [keys]
    split
    · exact ih
    · exact List.nodup_cons.mpr ⟨by assumption,ih⟩

theorem present (d b B : Nat) (k : Key) :
    k ∈ keys d b B ↔ ∃ i < B, key d (b+i) = k := by
  induction B with
  | zero => simp [keys]
  | succ n ih =>
    have e : k ∈ keys d b (n+1) ↔ k ∈ keys d b n ∨ key d (b+n)=k := by
      simp only [keys]
      split
      · rename_i h
        exact ⟨Or.inl,fun g => g.elim id (fun r => r ▸ h)⟩
      · simp [or_comm,eq_comm]
    rw [e,ih]
    constructor
    · rintro (⟨i,h,r⟩|r)
      · exact ⟨i,by omega,r⟩
      · exact ⟨n,by omega,r⟩
    · rintro ⟨i,h,r⟩
      by_cases t : i=n
      · exact Or.inr (t ▸ r)
      · exact Or.inl ⟨i,by omega,r⟩

def members (d b : Nat) : Nat → Key → List Nat
  | 0, _ => []
  | n+1, k => if key d (b+n)=k then n :: members d b n k else members d b n k

theorem member (d b B i : Nat) (k : Key) :
    i ∈ members d b B k ↔ i < B ∧ key d (b+i) = k := by
  induction B with
  | zero => simp [members]
  | succ n ih =>
    rw [members]
    split <;> simp only [List.mem_cons,ih] <;>
      by_cases h : i=n
    all_goals first | subst i; simp_all | simp [h,show i<n+1 ↔ i<n by omega]

theorem membersDistinct (d b B : Nat) (k : Key) : (members d b B k).Nodup := by
  induction B with
  | zero => simp [members]
  | succ n ih =>
    rw [members]
    split
    · exact List.nodup_cons.mpr ⟨by simp [member],ih⟩
    · exact ih

def total : List Key → (Key → Nat) → Nat
  | [], _ => 0
  | k::l, f => f k + total l f
def mass (d b B : Nat) (w : Nat → Nat) (k : Key) :=
  bill (fun i => if key d (b+i) = k then w (b+i) else 0) B

theorem one (l : List Key) (nd : l.Nodup) (k : Key) (v : Nat) :
    total l (fun j => if k=j then v else 0) = if k ∈ l then v else 0 := by
  induction l with
  | nil => simp [total]
  | cons a l ih =>
    obtain ⟨h,g⟩ := List.nodup_cons.mp nd
    simp only [total] at ih ⊢
    rw [ih g]
    by_cases p : k=a
    · subst k; simp [h]
    · simp [p]

theorem totalAdd (l : List Key) (f g : Key → Nat) :
    total l (fun k => f k + g k) = total l f + total l g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [total] at ih ⊢
    omega

theorem group (d b B : Nat) (w : Nat → Nat) :
    total (keys d b B) (mass d b B w) = bill (fun i => w (b+i)) B := by
  suffices ∀ n ≤ B, total (keys d b B) (mass d b n w) = bill (fun i => w (b+i)) n from
    this B (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro _
    unfold mass
    simp only [bill]
    generalize keys d b B = l
    induction l <;> simp_all [total]
  | succ n ih =>
    intro h
    have r := ih (by omega)
    unfold mass at r ⊢
    simp only [bill]
    rw [totalAdd,r,one _ (distinct _ _ _),if_pos ((present _ _ _ _).mpr ⟨n,h,rfl⟩)]

theorem weighted (d b B : Nat) (w : Nat → Nat) (f : Key → Nat) :
    total (keys d b B) (fun k => f k * mass d b B w k) =
    bill (fun i => f (key d (b+i)) * w (b+i)) B := by
  rw [← group d b B (fun x => f (key d x) * w x)]
  apply congrArg (total _)
  funext k
  unfold mass
  rw [← TripleAverage.scale]
  apply congrArg (fun g => bill g B)
  funext i
  by_cases e : key d (b+i)=k <;> simp [e]

def size (d b B : Nat) := mass d b B (fun _ => 1)

theorem size_eq (d b B : Nat) (k : Key) :
    size d b B k = (members d b B k).length := by
  unfold size mass
  induction B with
  | zero => rfl
  | succ n ih =>
    rw [bill,ih,members]
    by_cases h : key d (b+n)=k <;> simp [h]

theorem partitionSize (d b B : Nat) : total (keys d b B) (size d b B) = B := by
  unfold size
  rw [group]
  induction B with
  | zero => rfl
  | succ n ih => rw [bill,ih]

end WordClasses
