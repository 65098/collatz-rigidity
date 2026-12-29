import PortalCount
import JointEntry
namespace PortalUnion
open PortalCount FirstClock CrossScale Clock24 WordCover OddCharge WordClasses
open Classical
def Via (x b a s t i : Nat) := Fresh x b s t ∧ i<t ∧ run b i=a

theorem lock {x b c a s r t u i j : Nat}
    (free : ∀ k l,run x k=run x l → k=l)
    (p : Via x b a s t i) (q : Via x c a r u j) :
    i=j ∧ t=u ∧ odds b i+s=odds c j+r := by
  have h := p.2.2.trans q.2.2.symm
  have e := FirstClock.clock _ _ _ _ _ _ _ _ _ free p.1 q.1 h
  subst j
  have l := p.2.1
  have m := q.2.1
  have eq : t=u := by
    have v : t<u → u≤i := fun lt => FirstClock.ordered _ _ _ _ _ _ _ _ p.1 q.1 lt h
    have w : u<t → t≤i := fun lt => FirstClock.ordered _ _ _ _ _ _ _ _ q.1 p.1 lt h.symm
    omega
  subst u
  have g := p.1.1.2
  have f := q.1.1.2
  rw [← Nat.add_sub_of_le (Nat.le_of_lt l),ChargeLanding.splitOdds,ChargeLanding.splitOdds x,h] at g
  rw [← Nat.add_sub_of_le (Nat.le_of_lt l),ChargeLanding.splitOdds,ChargeLanding.splitOdds x] at f
  omega

theorem whole {x b c a s t i : Nat} (p : Via x b a s t i) (h : EqWord i b c) :
    Via x c a s t i := by
  have v := p.2.1
  have g := WordCover.extend h (show i≤t by omega)
  refine ⟨⟨⟨g.1.symm.trans p.1.1.1,by rw [← g.2];exact p.1.1.2⟩,?_⟩,v,h.1.symm.trans p.2.2⟩
  intro j l e
  by_cases r : i≤j
  · exact p.1.2 j l ((WordCover.extend h r).1.trans e)
  have w := nested e (i-j)
  rw [Nat.add_sub_of_le (by omega : j≤i)] at w
  exact p.1.2 i v (h.1.trans w)

def Early (x a p b : Nat) := unit b ∧ ∃ s t i, i≤p ∧ Via x b a s t i

theorem single (x a p Y : Nat) (free : ∀ k l,run x k=run x l → k=l) :
    10000^p * bill (fun b => bit (Early x a p b)) Y ≤ 13472^p * 100000000 := by
  by_cases g : ∃ c, Early x a p c
  · obtain ⟨c,_,s,t,i,l,h⟩ := g
    have u : bill (fun b => bit (Early x a p b)) Y ≤ cnt Y i a := by
      apply HubVariance.mono
      intro b _
      by_cases v : Early x a p b
      · obtain ⟨r,w,j,_,z⟩ := v.2
        have f := (lock free h z).1
        subst j
        simp [bit,v,v.1,z.2.2]
      · simp [bit,v]
    have d := Nat.le_trans (Nat.mul_le_mul_left (10000^i) u)
      (Nat.le_trans (cost Y i a) (Nat.mul_le_mul_left _ (PortalWeights.cert a).2.1))
    rw [← Nat.add_sub_of_le l,Nat.pow_add,Nat.pow_add,Nat.mul_comm (10000^i),Nat.mul_comm (13472^i),
      Nat.mul_assoc,Nat.mul_assoc (13472^_)]
    rw [Nat.add_sub_of_le l]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide : 10000≤13472) _) d
  · have h (b : Nat) : ¬Early x a p b := fun v => g ⟨b,v⟩
    have z (n : Nat) : bill (fun b => bit (Early x a p b)) n=0 := by
      induction n with
      | zero => rfl
      | succ n ih => rw [bill,ih];simp [bit,h]
    rw [z,Nat.mul_zero];omega

def SomeEarly (x R p b : Nat) := ∃ a<R, Early x a p b
theorem unionBound (x R p Y : Nat) (free : ∀ k l,run x k=run x l → k=l) :
    10000^p * bill (fun b => bit (SomeEarly x R p b)) Y ≤ R*(13472^p*100000000) := by
  induction R with
  | zero =>
    have h (b : Nat) : ¬ SomeEarly x 0 p b := by simp [SomeEarly]
    have z (n : Nat) : bill (fun b => bit (SomeEarly x 0 p b)) n=0 := by
      induction n with
      | zero => rfl
      | succ n ih => rw [bill,ih];simp [bit,h]
    rw [z];simp
  | succ R ih =>
    have l : bill (fun b => bit (SomeEarly x (R+1) p b)) Y ≤
        bill (fun b => bit (SomeEarly x R p b)) Y + bill (fun b => bit (Early x R p b)) Y := by
      rw [← TripleAverage.add]
      apply HubVariance.mono
      intro b _
      by_cases h : SomeEarly x (R+1) p b
      · obtain ⟨a,i,e⟩ := h
        rcases (show a<R ∨ a=R by omega) with g|g
        · have u : SomeEarly x R p b := ⟨a,g,e⟩
          simp [bit,u];split <;> omega
        · subst a; simp [bit,e];split <;> omega
      · simp [bit,h]
    apply Nat.le_trans (Nat.mul_le_mul_left _ l)
    rw [Nat.mul_add,Nat.succ_mul R]
    exact Nat.add_le_add ih (single x R p Y free)
#print axioms lock
#print axioms whole
#print axioms unionBound
end PortalUnion
