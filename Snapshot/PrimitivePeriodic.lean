-- Lean 4.19.0. Requires the collaborative Proofs.ReverseExact module.
import PrimitiveTail
import PrimitiveAll
namespace PrimitivePeriodic
open PrimitiveTail PrimitiveRoots ReverseSieve CrossScale Clock24 WordCover OddCharge
open Classical

theorem pass {x n : Nat} (p : MinimalUnit x) : ShortPass n x :=
  ⟨p.1,fun y i _ u e => noGrowth p y i u e⟩

theorem iffRows (x n : Nat) :
    ShortPass n x ↔ x%3≠0 ∧ ∀ r, Valid r → r.depth<n → x%modulus r≠r.residue := by
  constructor
  · intro p
    refine ⟨p.1,?_⟩
    intro r t l e
    obtain ⟨y,u,g,a⟩ := (exactDepth x r.depth).mpr ⟨r,t,rfl,e⟩
    exact Nat.not_lt_of_ge (p.2 y _ l u g) a
  · rintro ⟨u,h⟩
    refine ⟨u,?_⟩
    intro y i l p e
    apply Nat.le_of_not_gt
    intro a
    obtain ⟨r,t,d,g⟩ := (exactDepth x i).mp ⟨y,p,e,a⟩
    exact h r t (by omega) g

theorem transfer {x y n : Nat} (e : x%3^(n+1)=y%3^(n+1))
    (p : ShortPass n x) : ShortPass n y := by
  have m (i : Nat) (l : i≤n+1) : x%3^i=y%3^i := by
    have a := congrArg (fun z => z%3^i) e
    simpa only [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 3 l)] using a
  rw [iffRows] at p ⊢
  refine ⟨by simpa only [Nat.pow_one] using (show y%3^1≠0 from by rw [← m 1 (by omega),Nat.pow_one]; exact p.1),?_⟩
  intro r h t
  have a := Competition.oddsBound r.src r.depth
  rw [h.2.2.2.2.2] at a
  unfold modulus
  rw [← m _ (by omega)]
  exact p.2 r h t

theorem periodic {x y n : Nat} (e : x%3^(n+1)=y%3^(n+1)) :
    ShortPass n x ↔ ShortPass n y := ⟨transfer e,transfer e.symm⟩

theorem filtered (d k : Nat) (F : Nat → Prop) (g : 9*k≤d) :
    20^k*tally (fun x => F x ∧ ShortPass (9*k) x) (2^d) ≤
    20^k*tally (fun x => F x ∧ MinimalUnit x) (2^d) +
    22*(9*k+1)*(19^k*2^d)+20^k*2^(2*(9*k)) := by
  have m : tally (fun x => F x ∧ ShortPass (9*k) x) (2^d) +
      tally MinimalUnit (2^d) ≤
      tally (fun x => F x ∧ MinimalUnit x) (2^d) + tally (ShortPass (9*k)) (2^d) := by
    unfold tally
    rw [← TripleAverage.add,← TripleAverage.add]
    apply HubVariance.mono
    intro i _
    by_cases t : F i
    · simp [t,Nat.add_comm]
    by_cases z : MinimalUnit i
    · simp [bit,t,z,pass (n:=9*k) z]
    · simp [bit,t,z]
  have a := Nat.mul_le_mul_left (20^k) m
  have b := Nat.mul_le_mul_left (20^k) (smallError d k)
  simp only [Nat.mul_add] at a b
  have c := late d k g
  omega

#print axioms periodic
#print axioms filtered
end PrimitivePeriodic
