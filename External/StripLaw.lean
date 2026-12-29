-- Lean 4.30.0-rc2. Exact conditional law for the simultaneous value and odd-count test.
import StripRegular
import GuardRankNormal
import StripLiftRisk
namespace StripLaw
open ActiveWalk StripRegular SummitTree PrimitiveRoots GuardRankNoise Classical Clock24
open CrossScale ChargeLanding GuardSourceTower
noncomputable section

theorem law {a b : Arm} {s : S} (p : MatchState a b s) (n : ℕ) :
    (tally (miss a b n) (2^n):ℝ)/2^n=tree live n s := by
  let K := a.p+b.p+2*n
  have v (m : ℕ) (t : S) (l : t.1+m≤K) : tree (flag K) m t=tree live m t := by
    induction m generalizing t with
    | zero =>
      by_cases f : t=dead
      · subst t;simp [tree,flag,live]
      simp [tree,flag,live,f,show t.1≤K by omega]
    | succ m ih =>
      have x : (L t).1+m≤K := by unfold L;split <;> simp only <;> omega
      have y : (R t).1+m≤K := by unfold R;split_ifs <;> simp only <;> omega
      rw [tree,tree,mean,mean,ih _ x,ih _ y]
  have eq : near K n a b=miss a b n := by
    funext i
    have := StripLiftRisk.oddLe (val a i) n
    have e := StripLiftRisk.oddLe (val b i) n
    unfold near ActiveWalk.index K
    exact propext (and_iff_left (by omega))
  have q : s.1+n≤K := by unfold K;rcases p with ⟨l,_⟩|⟨l,_⟩ <;> omega
  rw [← eq,← v _ _ q]
  change frac K n a b=_
  rcases p with p|p
  · exact fracEq _ _ _ _ _ p
  rw [ActiveWalk.sym];exact fracEq _ _ _ _ _ p

def except (h : ℕ) := (Finset.range (2^(h+1))).filter
    (fun x => ¬ good (arm x (h+1)) (arm (x+1) (h+1)))

theorem count (P : ℕ → Prop) (m : ℕ) :
    (tally P m:ℝ)=((Finset.range m).filter P).card := by
  rw [GuardArmWalk.asSum,← Finset.sum_boole];simp [WordCover.bit]

theorem paid : Summable (mass except) := by
  apply Summable.of_nonneg_of_le (fun h => by unfold mass;positivity) _
    ((summable_nat_add_iff 1).mpr (spent peak))
  intro h
  have p : MatchState ⟨0,0⟩ ⟨1,0⟩ peak := .inl (by simp [Rep,peak])
  apply le_trans _ (control p (h+1))
  unfold mass StripRegular.cost
  rw [count]
  unfold irregular
  simp [except,endArm,arm,ActiveWalk.index,val,add_comm 1]
  exact le_rfl

def portion (h x n : ℕ) := ((StripHoles.live h n (h+1+n) x).card:ℝ)/(2:ℝ)^n

theorem exactPortion {h x : ℕ} (u : x<2^(h+1)) {s : S}
    (p : MatchState (arm x (h+1)) (arm (x+1) (h+1)) s) (n : ℕ) :
    portion h x n=tree live n s := by
  rw [← law p,count]
  have e : StripHoles.live h n (h+1+n) x =
      (Finset.range (2^n)).filter (miss (arm x (h+1)) (arm (x+1) (h+1)) n) := by
    apply Finset.filter_congr
    intro i a
    have z := Nat.mul_le_mul_left (2^(h+1)) (Finset.mem_range.mp a)
    rw [Nat.mul_succ,← pow_add] at z
    have y := DeepFork.shadow (x+1) i (h+1)
    rw [add_right_comm x 1] at y
    have v := DeepFork.shadow x i (h+1)
    unfold SummitResidue.Bad
    rw [Nat.mod_eq_of_lt (by omega : x+2^(h+1)*i<2^(h+1+n)),shifted,
      shifted (x+2^(h+1)*i+1),splitOdds,splitOdds (x+2^(h+1)*i+1),v.1,v.2,y.1,y.2]
    rfl
  rw [portion,e]

theorem gap {x m : ℕ} {s : S} (p : MatchState (arm x m) (arm (x+1) m) s) :
    AdjacentSmall.gap x m=s.1 := by
  unfold AdjacentSmall.gap
  rcases p with ⟨l,_⟩|⟨l,_⟩ <;> simp only [arm] at l <;> omega

#print axioms law
#print axioms paid
#print axioms exactPortion
end
end StripLaw
