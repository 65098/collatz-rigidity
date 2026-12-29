-- Lean 4.30.0-rc2. Common relative clocks on all ordered pairs, no pivot equality.
import GuardLinkPoolPhase
namespace GuardLinkPoolOrder
open GuardLinkPoolPhase ForestPoolPairs GuardDualSlope IslandPortRatioPoolWord
open IslandPortRatioPoolMatch IslandPortRatioPalette IslandPortRatioRelay StripTriStamp Finset Classical
noncomputable section
variable {n : ℕ} {P Q : Pair n} {E V : Finset ℕ}
def order (P : Pair n) (j : Col n) (b : Bool) (x y : ℕ) : Bool :=
  decide (rem0 P j b x < rem0 P j b y)
theorem rounded (p : real P) {x y} (s : x∈rows P) (t : y∈rows P) (j) (b) :
    disp P j b x y/(m P j b:ℤ) =
      (value P j b x:ℤ)-value P j b y-(if order P j b x y then 1 else 0) := by
  have h : rem0 P j b x<m P j b := Nat.mod_lt _ (pos P j b)
  have c : rem0 P j b y<m P j b := Nat.mod_lt _ (pos P j b)
  have M : (0:ℤ)<m P j b := by exact_mod_cast pos P j b
  rw [identity p s t,add_comm,Int.add_mul_ediv_left _ _ M.ne']
  unfold order
  by_cases e : rem0 P j b x<rem0 P j b y
  · simp only [decide_eq_true e,↓reduceIte]
    have q := Int.ediv_eq_zero_of_lt (show (0:ℤ)≤(rem0 P j b x:ℤ)-rem0 P j b y+m P j b by omega)
      (show (rem0 P j b x:ℤ)-rem0 P j b y+m P j b<m P j b by omega)
    rw [Int.add_ediv_of_dvd_right (dvd_refl _),Int.ediv_self M.ne'] at q
    omega
  simp only [decide_eq_false e,Bool.false_eq_true,↓reduceIte]
  rw [Int.ediv_eq_zero_of_lt (by omega) (by omega)]
  omega
theorem compare (p : real P) (q : real Q) (k : key P=key Q)
    {x y X Y} (s : x∈rows P) (t : y∈rows P) (S : X∈rows Q) (T : Y∈rows Q)
    {j : Col n} {b : Bool} (h : value P j b x=value Q j b X)
    (g : value P j b y=value Q j b Y) (e : order P j b x y=order Q j b X Y) :
    let d := ((baseX P x:ℤ)-baseX Q X)-((baseX P y:ℤ)-baseX Q Y)
    disp P j b x y/(m P j b:ℤ)=disp Q j b X Y/(m Q j b:ℤ) ∧
      (a P j b:ℤ)*|d| < m P j b := by
  intro d
  have K : tag (row P) j=tag (row Q) j := congrArg (fun c : Key n => (c.2 j).2) k
  have A : a P j b=a Q j b := by
    cases b
    · exact congrArg (fun v : Tag => 3^v.1.1.2) K
    exact congrArg (fun v : Tag => 3^v.1.2.2) K
  have M : m P j b=m Q j b := by
    cases b
    · exact congrArg (fun v : Tag => 2^v.1.1.1) K
    exact congrArg (fun v : Tag => 2^v.1.2.1) K
  have I : disp P j b x y/(m P j b:ℤ)=disp Q j b X Y/(m Q j b:ℤ) := by
    rw [rounded p s t,rounded q S T,h,g,e]
  refine ⟨I,?_⟩
  rw [←M] at I
  have H : 0<(m P j b:ℤ) := by exact_mod_cast pos P j b
  have eq : (a P j b:ℤ)*d=disp P j b x y-disp Q j b X Y := by
    unfold d disp; rw [←A];ring
  rw [←abs_of_nonneg (Int.natCast_nonneg (a P j b)),←abs_mul,eq,abs_lt]
  have r (x : ℤ) := Int.emod_add_mul_ediv x (m P j b)
  have u := r (disp P j b x y)
  rw [I] at u
  have v := r (disp Q j b X Y)
  have := Int.emod_nonneg (disp P j b x y) H.ne'
  have := Int.emod_nonneg (disp Q j b X Y) H.ne'
  have := Int.emod_lt_of_pos (disp P j b x y) H
  have := Int.emod_lt_of_pos (disp Q j b X Y) H
  omega
#print axioms compare
end
end GuardLinkPoolOrder
