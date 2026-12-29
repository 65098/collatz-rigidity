import RapidBudget
namespace RapidFiber
open GuardClockTail Finset Classical CrossScale Clock24 FloorVisits RapidBudget RapidCut RapidClock
noncomputable section
variable {n b x y z M t u : ℕ}

def fiber (M n b z t : ℕ) :=
  (Ico M (2*M)).filter fun x => x ∉ PortResidualMask.blocked n ∧
    Landing (2^b) x z t ∧ LandingBudget.spent x t b ≤ 12061

def times (M n b z : ℕ) := (range (5*n+1)).filter fun t => (fiber M n b z t).Nonempty
def span (n : ℕ) := 10*RapidClock.error n + 50

theorem same (a : x ∈ fiber M n b z t) (g : y ∈ fiber M n b z t)
    (d : 4*t ≤ z) : odds x t ≤ odds y t := by
  by_contra! e
  obtain ⟨m,_,p,_⟩ := mem_filter.mp a
  obtain ⟨v,_,q,_⟩ := mem_filter.mp g
  have f := (mem_Ico.mp m).1
  have h := (mem_Ico.mp v).2
  have j := (GuardPackSpace.line p rfl).1
  have k := (GuardPackSpace.line q rfl).2
  have L := Competition.oddsBound y t
  have w := Nat.mul_le_mul_left (2^t) (show 4*odds y t ≤ z by omega)
  have c := (Nat.mul_le_mul_right x (Nat.pow_le_pow_right (by decide : 0 < 3)
    (show odds y t+1 ≤ odds x t by omega))).trans j
  rw [pow_succ] at c
  linarith only [c,w,k,Nat.mul_lt_mul_of_pos_left (show y<2*x by omega)
    (by positivity : 0<3^odds y t),Nat.zero_le (3^odds y t*x)]

theorem width (p : 2^b ≤ M) (a : bottom n ≤ b) (g : 2^(b-1) ≤ z) (l : t ≤ 5*n) :
    (fiber M n b z t).card * 2^b ≤ 48245*M := by
  let A := fiber M n b z t
  rcases A.eq_empty_or_nonempty with h|v
  · rw [show fiber M n b z t = ∅ from h];simp
  let x := A.min' v
  let y := A.max' v
  have X : x ∈ fiber M n b z t := min'_mem A v
  have Y : y ∈ fiber M n b z t := max'_mem A v
  obtain ⟨_,_,c,C⟩ := mem_filter.mp X
  obtain ⟨r,_,s,_⟩ := mem_filter.mp Y
  have u : 4*t ≤ z := by have := wide a;omega
  have eq := le_antisymm (same Y X u) (same X Y u)
  have line1 := LandingBudget.line (K:=12061) c le_rfl (by norm_num;exact C)
  have line2 := (GuardPackSpace.line s eq).1
  have dist : z*y ≤ z*x + 12061*y := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos t)
    linarith only [Nat.mul_le_mul_right y line1,Nat.mul_le_mul_right x line2]
  have sub : A ⊆ Icc x y := fun _ m => mem_Icc.mpr ⟨min'_le _ _ m,le_max' _ _ m⟩
  have count := card_le_card sub
  rw [Nat.card_Icc] at count
  have xy : x ≤ y := min'_le _ _ (max'_mem A v)
  have dz : 2^b ≤ 2*z := by
    have e := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : b ≤ b-1+1)
    rw [pow_succ'] at e
    omega
  apply le_trans (Nat.mul_le_mul_right (2^b) (show A.card ≤ y-x+1 by omega))
  have d1 := congrArg (fun j => z*j) (Nat.sub_add_cancel xy)
  dsimp at d1
  linarith only [dist,Nat.mul_le_mul_left (y-x) dz,d1,p,(mem_Ico.mp r).2]

theorem ratio (a : x ∈ fiber M n b z t) (g : y ∈ fiber M n b z u)
    (d : 2*t ≤ z) (h : 0<M) :
    2^t*3^odds y u ≤ 12*2^u*3^odds x t := by
  obtain ⟨m,_,p,_⟩ := mem_filter.mp a
  obtain ⟨v,_,q,_⟩ := mem_filter.mp g
  have f := (mem_Ico.mp m).2
  have k := (mem_Ico.mp v).1
  have j := (GuardPackSpace.line p rfl).2
  have r := (GuardPackSpace.line q rfl).1
  have s := Competition.oddsBound x t
  have w := Nat.mul_le_mul_left (2^t) (show 2*odds x t ≤ z by omega)
  have A : 2^t*z ≤ 12*3^odds x t*y := by
    linarith only [j,w,Nat.mul_le_mul_left (3^odds x t) (show x ≤ 6*y by omega)]
  apply Nat.le_of_mul_le_mul_right _ (show 0<y by omega)
  linarith only [Nat.mul_le_mul_left (2^u) A,Nat.mul_le_mul_left (2^t) r]

theorem near (p : 2^t * 3^odds y u ≤ 12 * 2^u * 3^odds x t)
    (a : |dev x t| ≤ RapidClock.error n) (c : |dev y u| ≤ RapidClock.error n) :
    t < u + span n := by
  have g := (abs_le.mp a).2
  have h := (abs_le.mp c).1
  unfold dev at g h
  have f : 2*odds x t ≤ t+RapidClock.error n := by
    exact_mod_cast (show 2*(odds x t:ℝ) ≤ t+(RapidClock.error n:ℝ) by linarith only [g])
  have j : u ≤ 2*odds y u+RapidClock.error n := by
    exact_mod_cast (show (u:ℝ) ≤ 2*(odds y u:ℝ)+(RapidClock.error n:ℝ) by linarith only [h])
  by_contra! e
  unfold span at e
  let m := (t-u-4)/5
  have d : odds x t ≤ odds y u+3*m := by unfold m; omega
  have w : u+4+5*m ≤ t := by unfold m;omega
  have k : 3^(3*m) ≤ 2^(5*m) := by
    rw [pow_mul,pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  have L := Nat.pow_le_pow_right (by decide : 0 < 2) w
  have R := Nat.pow_le_pow_right (by decide : 0 < 3) d
  rw [pow_add,pow_add] at L
  rw [pow_add] at R
  have M := R.trans (Nat.mul_le_mul_left _ k)
  linarith only [p,Nat.mul_le_mul_right (3^odds y u) L,
    Nat.mul_le_mul_left (12*2^u) M,show 0 < 2^u * 3^odds y u * 2^(5*m) by positivity]

theorem narrow (h : 0<M) (p : 2*M ≤ 2^n) (a : bottom n ≤ b) (o : b≤n)
    (g : 2^(b-1) ≤ z) : (times M n b z).card ≤ span n := by
  let S := times M n b z
  rcases S.eq_empty_or_nonempty with l|v
  · rw [show times M n b z=∅ from l];simp
  let j := S.min' v
  obtain ⟨m,y,Y⟩ := mem_filter.mp (show j ∈ times M n b z from min'_mem S v)
  have devBound {i x} (r : i ∈ range (5*n+1)) (X : x ∈ fiber M n b z i) :
      |GuardClockTail.dev x i| ≤ RapidClock.error n := by
    obtain ⟨s,e,u,_⟩ := mem_filter.mp X
    exact clock ((mem_Ico.mp s).2.le.trans p) e a o u (Nat.le_of_lt_succ (mem_range.mp r))
  have sub : S ⊆ Ico j (j+span n) := by
    intro i w
    obtain ⟨k,x,X⟩ := mem_filter.mp (show i ∈ times M n b z from w)
    have q := mem_range.mp k
    have f := wide a
    exact mem_Ico.mpr ⟨min'_le _ _ w,near (ratio X Y (by omega) h) (devBound k X) (devBound m Y)⟩
  exact (card_le_card sub).trans (by simp)
#print axioms narrow
end
end RapidFiber
