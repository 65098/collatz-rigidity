-- Lean 4.19.0 / 4.30-rc2. All levels above all distinct forward root sites.
import SpineFan
namespace FutureMinima
open SpineFan CrossScale Clock24 FloorRoot PrimitiveRoots PortMinimum OddCharge WordCover
open FloorUnion FloorBand Classical FloorVisits MobileTail ExitDeadline

def Values (a y : Nat) := ∃ z j, Hits z a ∧ Min z j y

theorem scale (r : Nat) : 2^r*19^(14*r)≤20^(14*r) := by
  rw [Nat.pow_mul 19,Nat.pow_mul 20,← Nat.mul_pow]
  exact Nat.pow_le_pow_left (by decide) _

theorem fanBound (a D r : Nat) (p : 0<a) (g : 126*r≤D) :
    2^r*tally (Fan a) (2^D)≤D*(23*2^D) := by
  have b := SpineFan.count a D (14*r) p (by omega)
  have y : 2^r*(9*(14*r))≤2^D := by
    by_cases z : r=0
    · simp [z]
    have z0 : 9*(14*r)≤2^7*2^r := by have := Nat.lt_two_pow_self (n:=r);omega
    apply Nat.le_trans (Nat.mul_le_mul_left _ z0)
    rw [← Nat.pow_add,← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by decide : 0<20) : 0<20^(14*r))
  rw [Nat.mul_left_comm]
  apply Nat.le_trans (Nat.mul_le_mul_left _ b)
  rw [Nat.mul_left_comm (2^r) D,Nat.mul_left_comm (20^(14*r)) D]
  apply Nat.mul_le_mul_left
  rw [Nat.mul_add,Nat.mul_left_comm (2^r) 22,← Nat.mul_assoc (2^r) (19^_),
      Nat.mul_left_comm (2^r) (20^_),Nat.mul_left_comm (20^_) 23]
  have x := Nat.mul_le_mul_right (2^D) (scale r)
  have u := Nat.mul_le_mul_left (20^(14*r)) y
  omega

theorem noDrop (d r : Nat) (g : 126*r≤d) :
    2^r*tally (fun y => y≤run y (9*(14*r))) (2^d) ≤ 24*2^d := by
  let k := 14*r
  let Y := radius d k
  let E := fun y => ¬Core Y (9*k) y
  have u : tally (fun y => y<Y) (2^d) ≤ Y := by
    apply cover _ (fun j y => y=j)
    · exact fun i _ h => ⟨i,h,rfl⟩
    · exact fun _ _ _ _ _ _ p q => p.trans q.symm
  have l : tally (fun y => y≤run y (9*k)) (2^d) ≤ tally E (2^d)+Y := by
    apply Nat.le_trans _ (Nat.add_le_add_left u _)
    unfold tally
    rw [← TripleAverage.add]
    apply HubVariance.mono
    intro i _
    by_cases h : E i
    · unfold bit;rw [if_pos h];split <;> omega
    · have b : Core Y (9*k) i := Classical.byContradiction h
      have := b.2
      unfold bit;repeat' first | omega | split
  have z : 2^r*Y≤2*2^d := by
    apply Nat.le_trans (Nat.mul_le_mul_left _ (falling (by unfold k;omega : 9*k≤d)))
    rw [← Nat.pow_add,← Nat.pow_succ']
    exact Nat.pow_le_pow_right (by decide) (by unfold k;omega)
  have v := prefLoss k d (by unfold k;omega)
  have t : 2^r*tally E (2^d)≤22*2^d := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by decide : 0<20) : 0<20^k)
    rw [Nat.mul_left_comm]
    apply Nat.le_trans (Nat.mul_le_mul_left _ v)
    rw [Nat.mul_left_comm (2^r) 22,Nat.mul_left_comm (20^k) 22,← Nat.mul_assoc (2^r)]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (scale r))
  apply Nat.le_trans (Nat.mul_le_mul_left _ l)
  rw [Nat.mul_add];omega

theorem budget (a d r : Nat) :
    tally (Values a) (2^d) ≤ tally (fun y => y≤run y (9*(14*r))) (2^d) +
      tally (Fan a) (2^(d+126*r)) := by
  let E := fun y => Values a y ∧ run y (9*(14*r))<y
  have b : tally E (2^d)≤1*tally (Fan a) (2^(d+126*r)) := by
    let R := fun w y => Min w 0 y
    apply sumCover _ _ R
    · rintro y l ⟨⟨z,j,h,m⟩,u⟩
      obtain ⟨n,e⟩ := m.2.1
      have v : n<9*(14*r) := Nat.lt_of_not_ge fun f =>
        Nat.not_lt_of_ge (MinCount.floor m m.1 e f) u
      have z0 := rise y n
      rw [e] at z0
      have w := Nat.mul_lt_mul_of_pos_left l (Nat.pow_pos (by decide : 0<2) : 0<2^n)
      rw [← Nat.pow_add] at w
      refine ⟨2^j*z,Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt z0 w)
        (Nat.pow_le_pow_right (by decide) (by omega)),⟨z,j,h,rfl⟩,?_⟩
      simpa only [R,PortMinimum.Min,Nat.pow_zero,Nat.one_mul] using m
    · intro w _ _
      apply cover _ (fun _ y => R w y)
      · exact fun _ _ h => ⟨0,by decide,h⟩
      · intro _ _ i _ j _ e f
        exact Nat.le_antisymm (PortMinimum.mono e f (Nat.le_refl _))
          (PortMinimum.mono f e (Nat.le_refl _))
  rw [Nat.one_mul] at b
  apply Nat.le_trans _ (Nat.add_le_add_left b _)
  unfold tally;rw [← TripleAverage.add]
  apply HubVariance.mono
  intro i _
  by_cases v : Values a i <;> simp [bit,E,v] <;> split <;> split <;> omega

theorem sparse (a d r : Nat) (p : 0<a) (l : 16384*r≤d) (h : d<16384*(r+1)) :
    2^r*tally (Values a) (2^d) ≤ 391024*2^d := by
  let D := d+126*r
  have u := fanBound a D (130*r) p (by unfold D;omega)
  have e : D≤17000*2^r := by unfold D;have := Nat.lt_two_pow_self (n:=r);omega
  have y := Nat.le_trans u (Nat.mul_le_mul_right _ e)
  have v : 2^r*tally (Fan a) (2^D)≤390000*2^d+1000*2^d := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by decide : 0<2) : 0<2^(127*r))
    rw [← Nat.mul_assoc,← Nat.pow_add]
    have f := Nat.pow_le_pow_right (by decide : 0<2) (show 127*r+r≤130*r by omega)
    apply Nat.le_trans (Nat.mul_le_mul_right _ f)
    apply Nat.le_trans y
    rw [← Nat.add_mul,show 127*r=r+126*r by omega,Nat.pow_add 2 r,
      show 390000+1000=17000*23 by decide]
    unfold D;rw [Nat.pow_add 2 d]
    exact Nat.le_of_eq (by ac_rfl)
  have t := Nat.mul_le_mul_left (2^r) (budget a d r)
  rw [Nat.mul_add] at t
  have w := noDrop d r (by omega)
  unfold D at v
  omega

theorem guarded {a y : Nat} (g : StableEntry.Guard a a) (p : Values a y) : a≤y := by
  obtain ⟨z,j,⟨r,e⟩,m⟩ := p
  obtain ⟨⟨t,v⟩,u⟩ := PortMinimum.base m
  exact g r y t u.1 (v.trans e.symm)
#print axioms sparse
#print axioms guarded
end FutureMinima
