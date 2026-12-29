import WordCover
namespace CoverBudget
open CrossScale Clock24 HeightGain FoldShell OddCharge WordCover TripleAverage
open Classical

def Early (a y : Nat) := ∀ i, 0<i → i≤a → 3*3^odds y i ≤ 2*2^i
def Late (a d y : Nat) := ∃ i, a<i ∧ i≤d ∧ 2*2^i < 3*3^odds y i

def Ally (H d x y : Nat) := EqWord d x y ∧ Low H d y
noncomputable def friends (N d b B x : Nat) :=
  bill (fun j => bit (Ally (2*N) d x (b+j))) B
noncomputable def failures (d b B x : Nat) :=
  bill (fun j => bit (¬ EqWord d x (b+j))) B
noncomputable def delayed (a d b B : Nat) :=
  bill (fun j => bit (Late a d (b+j))) B

theorem row (N d a b B x : Nat) (h : 2^d≤N) (hi : b+B≤2*N) :
    bill (fun j => bit (Early a (b+j))) B ≤
    friends N d b B x + failures d b B x + delayed a d b B := by
  unfold friends failures delayed
  rw [← TripleAverage.add,← TripleAverage.add]
  apply HubVariance.mono
  intro j hj
  by_cases e : Early a (b+j)
  · by_cases f : EqWord d x (b+j)
    · by_cases l : Late a d (b+j)
      · simp [bit,e,l]
      have q : Ally (2*N) d x (b+j) := by
        refine ⟨f,?_⟩
        intro i ii
        by_cases iz : i=0
        · rw [iz,run];omega
        apply lowSlope N i _ (by omega) (Nat.le_trans (Nat.pow_le_pow_right (by decide) ii) h)
        by_cases t : i≤a
        · exact e i (by omega) t
        exact Nat.le_of_not_lt (fun g => l ⟨i,by omega,ii,g⟩)
      simp [bit,e,q,f,l]
    · simp [bit,e,f];omega
  · simp [bit,e]

theorem few (N d a b B : Nat) (h : 2^d≤N) (hi : b+B≤2*N)
    (seeds : B≤8*bill (fun j => bit (Early a (b+j))) B) :
    B*bill (fun i => bit (16*friends N d b B (b+i) < B)) B ≤
    16*(bill (fun i => failures d b B (b+i)) B + B*delayed a d b B) := by
  have c (n t : Nat) : bill (fun _ => t) n = n*t := by
    induction n with
    | zero => simp [bill]
    | succ n ih => rw [bill,ih,Nat.succ_mul]
  rw [← scale,← c B (delayed a d b B),← TripleAverage.add,← scale]
  apply HubVariance.mono
  intro i _
  have := row N d a b B (b+i) h hi
  unfold bit
  split <;> omega

theorem allbad {N d b B x : Nat} (hx : live x=1) :
    friends N d b B x = bill (fun j => bit (Ally (2*N) d x (b+j) ∧ live (b+j)=1)) B := by
  unfold friends
  have eq (j : Nat) : (Ally (2*N) d x (b+j) ∧ live (b+j)=1) ↔ Ally (2*N) d x (b+j) :=
    ⟨And.left,fun f => ⟨f,(closed f.1).symm.trans hx⟩⟩
  simp only [eq]

theorem transfer (N d b B : Nat) (p : 1≤N) (q : 0<B) :
    bill (fun i => bit (¬ Covered (fun y => b≤y ∧ y<b+B) (2*N) d (b+i))) B ≤
    bill (fun i => miss (2*N) (run (b+i) d)) B +
    bill (fun i => bit (16*friends N d b B (b+i) < B)) B := by
  rw [← TripleAverage.add]
  apply HubVariance.mono
  intro i hi
  rw [partition _ _ _ _ (by omega)]
  apply Nat.add_le_add_left
  by_cases z : Access (fun y => b≤y ∧ y<b+B) (2*N) d (b+i)
  · simp [bit,z]
  have g : ∀ k≤B, bill (fun j => bit (Ally (2*N) d (b+i) (b+j))) k = 0 := by
    intro k
    induction k with
    | zero => simp [bill]
    | succ k ih =>
      intro h
      have no : ¬ Ally (2*N) d (b+i) (b+k) :=
        fun t => z ⟨b+k,⟨by omega,by omega⟩,t⟩
      rw [bill,ih (by omega)]
      simp [bit,no]
  unfold friends
  rw [g B (by omega)]
  simp [bit,q];split <;> omega
#print axioms row
#print axioms few
#print axioms allbad
#print axioms transfer
end CoverBudget
