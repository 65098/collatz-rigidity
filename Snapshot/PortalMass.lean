import Proofs.Competition
import PortalUnion
namespace PortalMass
open CrossScale Clock24 WordCover WordClasses PortalUnion OddCharge PackingEnergy
open Classical
theorem swap (l : List Key) (f : Nat → Key → Nat) (n : Nat) :
    total l (fun k => bill (fun i => f i k) n) =
      bill (fun i => total l (f i)) n := by
  induction l with
  | nil =>
    simp only [total]
    induction n with
    | zero => rfl
    | succ n ih => rw [bill,← ih]
  | cons a l ih =>
    simp only [total,TripleAverage.add,ih]

theorem support (l : List Key) (h : l.Nodup) (s Y : Nat) (P : Nat → Prop) :
    total l (fun k => bit (k.2=s ∧ k.1<Y ∧ P k.1)) ≤ bill (fun z => bit (P z)) Y := by
  let f := fun z (k : Key) => if (z,s)=k then bit (P z) else 0
  have g (k : Key) : bit (k.2=s ∧ k.1<Y ∧ P k.1) =
      bill (fun z => f z k) Y := by
    rcases k with ⟨a,b⟩
    by_cases t : b=s
    · subst b
      simp only [f,Prod.mk.injEq,and_true]
      rw [Competition.single Y a (fun z => bit (P z))]
      by_cases u : a<Y <;> simp [bit,u]
    · simp [f,bit,t,Ne.symm t,Competition.empty]
  simp only [g,swap l f Y]
  apply HubVariance.mono
  intro i _
  unfold f
  rw [WordClasses.one l h (i,s) (bit (P i))]
  split <;> omega

theorem bound (d b s Y : Nat) (P : Nat → Prop) :
    2*3^s*(bill (fun i => bit (odds (b+i) d=s ∧ run (b+i) d<Y ∧ P (run (b+i) d))) (2^d))^2 ≤
      bill (fun z => bit (P z)) Y * ((d+2)*4^d) := by
  let Q := fun k : Key => k.2=s ∧ k.1<Y ∧ P k.1
  have a := restricted d b s Q (fun _ h => h.1)
  have u := weighted d b (2^d) (fun _ => 1) (fun k => bit (Q k))
  simp only [Nat.mul_one] at u
  change 2*3^s*(bill (fun i => bit (Q (key d (b+i)))) (2^d))^2 ≤ _
  rw [← u]
  exact Nat.le_trans a (Nat.mul_le_mul_right _ (support _ (distinct d b (2^d)) s Y P))

theorem outlet (d b s Y x R p : Nat) (free : ∀ k l,run x k=run x l → k=l) :
    let W := bill (fun i => bit (odds (b+i) d=s ∧ run (b+i) d<Y ∧
      SomeEarly x R p (run (b+i) d))) (2^d)
    10000^p * (2*3^s*W^2) ≤ R*(13472^p*100000000)*((d+2)*4^d) := by
  intro W
  apply Nat.le_trans (Nat.mul_le_mul_left _ (bound d b s Y (SomeEarly x R p)))
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (unionBound x R p Y free)
#print axioms bound
#print axioms outlet
end PortalMass
