import Proofs.FlowCover
import ClockEscape
import MobileLedger

/- Lean 4.19.0. Built against the CollatzResearch snapshot including
   Proofs.FlowCover, ClockEscape and MobileLedger (2026-12-28). -/
namespace ForkScreen
open CrossScale Clock24 ClockProgress ChargeLanding FloorRoot FloorBand
open FloorTernary HeightGain CentralSupport WordCover WordClasses

theorem uncertified {z y : Nat} (f : Free z) (v : Hits z y) (H d : Nat) :
    ¬Safe H (run y d) := by
  rintro ⟨j,p,_⟩
  have b := (reach y d).mpr ⟨j,p⟩
  obtain ⟨i,h⟩ := v
  obtain ⟨a,e⟩ := (reach y i).mp b
  rw [h] at e
  have k : run z (a+2) = run z a := by rw [shifted,e];decide
  have u := f _ _ k
  omega

theorem noDeficit {z y : Nat} (f : Free z) (v : Hits z y)
    {k a s : Nat} (sync : run (run y k) a=run z a)
    (gap : odds (run y k) a+s=odds z a) : s=0 := by
  obtain ⟨i,h⟩ := v
  have u := ClockEscape.deficitCap (t:=0) f h sync gap
  simpa [odds] using u

theorem screenWitness {z y c d J : Nat} {l : List FlowCover.Cell}
    (f : Free z) (v : Hits z y)
    (fine : Fine (FlowCover.tree J l) c d J y)
    (cheap : 48*c*FlowCover.tree J l 0 0 < 3^J) (M H : Nat) :
    Test (FloorUnion.radius d (steps c)) (9*steps c) M y ∧
    ¬Safe H (run y d) ∧ ¬FlowCover.Covered J l y := by
  refine ⟨⟨?_,fine.1.2⟩,uncertified f v H d,fun u => fine.2 (FlowCover.hot cheap u)⟩
  exact fun a ha i _ e => fine.1.1 ⟨a,ha,i,e⟩

-- Even if the two paths share an arbitrarily long tail, a far pair
-- cannot be charged to the same central key at time d.
theorem differentKeys {x y d M : Nat} (lo : 2^d≤x) (high : M<2^odds x d)
    (far : (3*M+4)*x + odds x d*y < (3*M+4)*y) :
    key d x ≠ key d y := by
  intro e
  have u : run x d=run y d := congrArg Prod.fst e
  have r : odds x d=odds y d := congrArg Prod.snd e
  have p := ForkCollision.separation u r (M:=M)
    (fun i hi _ => Nat.lt_of_lt_of_le high (FloorVisits.early lo (Nat.le_of_lt hi)))
  omega

theorem differentPayments {a : MobileLedger.Cell} {d i j W : Nat}
    (h : j<2^d) (g : i+W≤j)
    (size : a.q*(2*2^d)<(3*a.B+4)*W)
    (p : MobileLedger.Pay a d (key d (2^d+i))) :
    ¬MobileLedger.Pay a d (key d (2^d+j)) := by
  intro r
  exact Nat.not_lt_of_ge g (MobileLedger.tight h size p r)

#print axioms uncertified
#print axioms noDeficit
#print axioms screenWitness
#print axioms differentKeys
#print axioms differentPayments
end ForkScreen
