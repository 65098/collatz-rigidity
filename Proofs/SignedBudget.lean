import Proofs.Competition

namespace Competition
open CrossScale Clock24 OddCharge

-- t is the absolute clock. At t<e the excluded suffix cannot fit.
def other (Y n a z e t : Nat) :=
  if t<e then exactCount Y (n+1) a t
  else bill (rivals (n+1) a 0 z e (t-e)) Y

def signedCount (Y n a z p e : Nat) (d : Int) :=
  let t := (p:Int)+e+d
  if t<0 then 0 else other Y n a z e t.toNat

def intBudget (Y n a : Nat) (T : Int) :=
  if T<0 then 0 else budget Y n a T.toNat

def cumulative (Y n a z p e : Nat) (L : Int) :=
  bill (fun t => signedCount Y n a z p e ((t:Int)-(p+e))) ((p:Int)+e+L+1).toNat

theorem atClock (Y n a z p e t : Nat) :
    signedCount Y n a z p e ((t:Int)-(p+e)) = other Y n a z e t := by
  simp [signedCount,show (p:Int)+e+((t:Int)-(p+e))=t by omega]; omega

theorem positiveCost (Y n a z p e d : Nat) :
    signedCount Y n a z p e d = bill (rivals (n+1) a p z (p+e) d) Y := by
  rw [show (d:Int) = (↑(d+(p+e)) : Int)-(p+e) by omega,atClock]
  rw [other,if_neg (by omega),show d+(p+e)-e=d+p by omega]
  apply sumEq
  intro y _
  simp [rivals,Nat.add_assoc]

theorem splitClock (Y n a z e t : Nat) (r : run z e=a) (o : odds z e=1)
    (h : z%2=1) (cap : z<Y) :
    other Y n a z e t + (if t<e then 0 else exactCount Y n z (t-e)) =
      exactCount Y (n+1) a t := by
  unfold other
  split
  · simp
  · have m := excludeLast Y n a 0 z e (t-e) r o h cap
    simpa only [Nat.zero_add,Nat.add_zero,Nat.sub_add_cancel (show e≤t by omega)] using m

theorem shiftedBill (f : Nat → Nat) (e T : Nat) :
    bill (fun t => if t<e then 0 else f (t-e)) T = bill f (T-e) := by
  induction T with
  | zero => simp [bill]
  | succ t ih =>
    rw [bill,ih]
    by_cases h : t<e
    · simp [h,show t-e=0 by omega,show t+1-e=0 by omega]
    · rw [if_neg h,show t+1-e=t-e+1 by omega]; rfl

theorem intSum (Y n a : Nat) (T : Int) :
    intBudget Y n a T = bill (exactCount Y n a) (T+1).toNat := by
  unfold intBudget
  split
  · rw [show (T+1).toNat=0 by omega,bill]
  · rw [show (T+1).toNat=T.toNat+1 by omega]; rfl

theorem signedDifference (Y n a z p e : Nat) (L : Int) (r : run z e=a)
    (o : odds z e=1) (h : z%2=1) (cap : z<Y) :
    cumulative Y n a z p e L + intBudget Y n z (p+L) =
    intBudget Y (n+1) a ((p:Int)+e+L) := by
  rw [intSum,intSum,show ((p:Int)+L+1).toNat=((p:Int)+e+L+1).toNat-e by omega,
    ← shiftedBill]
  unfold cumulative
  rw [← TripleAverage.add]
  apply sumEq
  intro t _
  rw [atClock,splitClock _ _ _ _ _ _ r o h cap]

-- Integer numerator with common denominator 2^L for d ≤ L and L ≥ 0.
def numerator (Y n a z p e L : Nat) :=
  bill (fun t => 2^(p+e+L-t) * signedCount Y n a z p e ((t:Int)-(p+e))) (p+e+L+1)

theorem reweight (Y n a z p e L : Nat) :
    numerator Y n a z p e (L+1) =
    2*numerator Y n a z p e L + signedCount Y n a z p e (L+1 : Nat) := by
  unfold numerator
  rw [show p+e+(L+1)=p+e+L+1 by omega,bill,← TripleAverage.scale]
  rw [Nat.sub_self,Nat.pow_zero,Nat.one_mul,
    show (↑(p+e+L+1):Int)-(p+e)=↑(L+1:Nat) by omega]
  apply congrArg (fun n => n + _)
  apply sumEq
  intro t ht
  rw [show p+e+L+1-t=p+e+L-t+1 by omega,Nat.pow_succ,Nat.mul_comm _ 2,Nat.mul_assoc]

example : signedCount 10 0 1 5 0 4 (-2) = 1 := by decide
example : cumulative 10 0 1 5 0 4 (-5) = 0 := by decide
example : numerator 10 0 1 5 0 4 0 = 4 := by decide
end Competition
