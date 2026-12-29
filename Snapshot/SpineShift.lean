import JointEntry
namespace SpineShift
open CrossScale Clock24 ChargeLanding WordCover JointEntry

def Arr (w y k h : Nat) := run y k = w ∧ odds y k = h

theorem edge {w y z k h l L : Nat}
    (p : Arr w y k h) (a : EqWord L (2*y) (2*y+1))
    (b : EqWord L (3*y+2) (2^l*z)) (d : L ≤ k) (e : l ≤ k) :
    Arr w z (k-l) (h-1) ∧ 1 ≤ h := by
  have A := extend a (show L ≤ 1+k by omega)
  have B := extend b d
  have u : run (2*y) 1 = y := by simp [run,T]
  have v : run (2*y+1) 1 = 3*y+2 := by
    simp only [run,T]; split <;> omega
  have U : odds (2*y) 1 = 0 := by simp [odds,run]
  have V : odds (2*y+1) 1 = 1 := by simp [odds,run]
  obtain ⟨i,j⟩ := ClockLift.delay l z
  have r := A.1
  have s := A.2
  rw [shifted,shifted (2*y+1),u,v,p.1,B.1] at r
  rw [splitOdds,splitOdds (2*y+1),u,v,U,V,p.2,B.2] at s
  rw [← Nat.add_sub_of_le e,shifted,i] at r
  rw [← Nat.add_sub_of_le e,splitOdds,i,j] at s
  exact ⟨⟨r.symm,by omega⟩,by omega⟩

theorem lock {x y a t b u : Nat} (free : ∀ i j,run x i=run x j → i=j)
    (p : run y a=run x t) (q : run y b=run x u) :
    a+u=b+t ∧ odds y a+odds x u=odds y b+odds x t := by
  have E : run x (t+b)=run x (u+a) := by
    rw [shifted,shifted x u,← p,← q,← shifted,← shifted,Nat.add_comm a b]
  have F := free _ _ E
  have G : odds y a + odds (run x t) b = odds y b + odds (run x u) a := by
    rw [← p,← q,← splitOdds,← splitOdds,Nat.add_comm a b]
  have H := congrArg (odds x) F
  rw [splitOdds,splitOdds x u] at H
  omega

theorem port {x y w k h t d r : Nat} (free : ∀ i j,run x i=run x j → i=j)
    (p : Arr w y k h) (a : T w=run x t) (q : EndKey x y d r) :
    k+1=d+t ∧ h+w%2=odds x t := by
  have E : run y (k+1)=run x t := by rw [run,p.1,a]
  obtain ⟨i,j⟩ := lock free E q.1
  rw [odds,p.1,p.2,q.2] at j
  omega

theorem chain (w L : Nat) (y l : Nat → Nat) (k h N : Nat)
    (p : Arr w (y 0) k h) (big : L+2*N ≤ k)
    (good : ∀ i<N, EqWord L (2*y i) (2*y i+1) ∧
      EqWord L (3*y i+2) (2^(l i)*y (i+1)) ∧ l i ≤ 2) :
    ∀ i≤N, Arr w (y i) (k-OddCharge.bill l i) (h-i) ∧
      OddCharge.bill l i ≤ 2*i ∧ i ≤ h := by
  intro i
  induction i with
  | zero => intro; simpa [OddCharge.bill] using p
  | succ i ih =>
    intro hi
    obtain ⟨a,b,c⟩ := ih (by omega)
    obtain ⟨u,v,z⟩ := good i hi
    obtain ⟨r,s⟩ := edge a u v (by omega) (by omega)
    rw [OddCharge.bill,← Nat.sub_sub,← Nat.sub_sub]
    exact ⟨r,by omega,by omega⟩

#print axioms edge
#print axioms port
#print axioms chain
end SpineShift
