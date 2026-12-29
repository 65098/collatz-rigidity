import LoadMask
namespace LoadFiber
open GuardClockTail Finset Classical CrossScale Clock24 FloorVisits RapidCut TimedClock RapidWeights LoadPath
noncomputable section
variable {n M H x y z t u : ℕ}

structure Window (M H : ℕ) : Prop where
  pos : 0 < M
  large : 2^60 ≤ bits M
  lo : (bits M)^12 ≤ H
  hi : H ≤ 2^bottom (bits M)

def band (M H z t : ℕ) := (Ico M (2*M)).filter fun x =>
  x ∉ LoadMask.except M ∧ Landing H x z t
def times (M H z : ℕ) := (range (5*bits M+1)).filter fun t => (band M H z t).Nonempty
def slots (n : ℕ) := 10*drift n + 50
def coeff (n : ℕ) := slots n * (4*toll n + 1)

theorem ceiling (w : Window M H) : H ≤ M :=
  w.hi.trans ((Nat.pow_le_pow_right (by decide : 0<2) (by omega)).trans (RapidSites.room w.pos w.large))

theorem floorBound (w : Window M H) (v : z ∈ targets H) : 4*toll (bits M) ≤ z := by
  have h := RapidBudget.room w.large
  have e := (Nat.le_self_pow (by decide : 12≠0) (bits M)).trans w.lo
  have := (mem_Icc.mp v).1
  have := w.large
  unfold toll gap
  omega

theorem line (w : Window M H) (a : x ∈ band M H z t) :
    |dev x t| ≤ drift (bits M) ∧ 2^t*z ≤ 3^odds x t*x + 2^t*toll (bits M) := by
  obtain ⟨s,d,g⟩ := mem_filter.mp a
  have e : x ∉ PortResidualMask.blocked (bits M) := fun m => d (mem_union_left _ m)
  have f : pass M x := by
    by_contra v
    exact d (mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨s,e⟩,v⟩))
  exact control w.pos w.large s e f w.lo w.hi g

theorem same (w : Window M H) (v : z ∈ targets H) (a : x ∈ band M H z t)
    (g : y ∈ band M H z t) : odds x t ≤ odds y t := by
  by_contra! e
  obtain ⟨m,_,p⟩ := mem_filter.mp a
  have f := (mem_Ico.mp m).1
  have h := (mem_Ico.mp (mem_filter.mp g).1).2
  have c := (Nat.mul_le_mul_right x (Nat.pow_le_pow_right (by decide : 0 < 3)
    (show odds y t+1 ≤ odds x t by omega))).trans (lower p)
  rw [pow_succ] at c
  linarith only [c,Nat.mul_le_mul_left (2^t) (floorBound w v),(line w g).2,
    Nat.mul_lt_mul_of_pos_left (show y<2*x by omega) (by positivity : 0<3^odds y t),
    Nat.zero_le (3^odds y t*x)]

theorem width (w : Window M H) (v : z ∈ targets H) (t : ℕ) :
    (band M H z t).card * H ≤ (4*toll (bits M)+1)*M := by
  let A := band M H z t
  rcases A.eq_empty_or_nonempty with h|b
  · rw [show band M H z t = ∅ from h];simp
  let x := A.min' b
  let y := A.max' b
  have X : x ∈ band M H z t := min'_mem A b
  have Y : y ∈ band M H z t := max'_mem A b
  obtain ⟨r,_,s⟩ := mem_filter.mp Y
  have eq := le_antisymm (same w v Y X) (same w v X Y)
  have line2 := lower s
  rw [eq] at line2
  have dist : z*y ≤ z*x + toll (bits M)*y := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos t)
    linarith only [Nat.mul_le_mul_right y (line w X).2,Nat.mul_le_mul_right x line2]
  have sub : A ⊆ Icc x y := fun _ m => mem_Icc.mpr ⟨min'_le _ _ m,le_max' _ _ m⟩
  have count := card_le_card sub
  rw [Nat.card_Icc] at count
  have xy : x ≤ y := min'_le _ _ (max'_mem A b)
  have dz : H ≤ 2*z := by have := (mem_Icc.mp v).1;omega
  apply le_trans (Nat.mul_le_mul_right H (show A.card ≤ y-x+1 by omega))
  have d1 := congrArg (fun j => z*j) (Nat.sub_add_cancel xy)
  dsimp at d1
  linarith only [dist,Nat.mul_le_mul_left (y-x) dz,d1,ceiling w,
    Nat.mul_le_mul_left (toll (bits M)) (mem_Ico.mp r).2.le]

theorem ratio (w : Window M H) (v : z ∈ targets H) (a : x ∈ band M H z t)
    (g : y ∈ band M H z u) : 2^t*3^odds y u ≤ 12*2^u*3^odds x t := by
  have f := (mem_Ico.mp (mem_filter.mp a).1).2
  have k := (mem_Ico.mp (mem_filter.mp g).1).1
  have r := lower (mem_filter.mp g).2.2
  have A : 2^t*z ≤ 12*3^odds x t*y := by
    linarith only [(line w a).2,Nat.mul_le_mul_left (2^t) (floorBound w v),
      Nat.mul_le_mul_left (3^odds x t) (show x ≤ 6*y by omega),Nat.zero_le (3^odds x t*y)]
  apply Nat.le_of_mul_le_mul_right _ (w.pos.trans_le k)
  linarith only [Nat.mul_le_mul_left (2^u) A,Nat.mul_le_mul_left (2^t) r]

theorem near (p : 2^t * 3^odds y u ≤ 12 * 2^u * 3^odds x t)
    (a : |dev x t| ≤ LoadPath.drift n) (c : |dev y u| ≤ LoadPath.drift n) :
    t < u + slots n := by
  have g := (abs_le.mp a).2
  have h := (abs_le.mp c).1
  unfold dev at g h
  have f : 2*odds x t ≤ t+LoadPath.drift n := by
    exact_mod_cast (show 2*(odds x t:ℝ) ≤ t+(LoadPath.drift n:ℝ) by linarith only [g])
  have j : u ≤ 2*odds y u+LoadPath.drift n := by
    exact_mod_cast (show (u:ℝ) ≤ 2*(odds y u:ℝ)+(LoadPath.drift n:ℝ) by linarith only [h])
  by_contra! e
  unfold slots at e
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

theorem narrow (w : Window M H) (v : z ∈ targets H) : (times M H z).card ≤ slots (bits M) := by
  let S := times M H z
  rcases S.eq_empty_or_nonempty with l|b
  · rw [show times M H z=∅ from l];simp
  let j := S.min' b
  obtain ⟨_,y,Y⟩ := mem_filter.mp (show j ∈ times M H z from min'_mem S b)
  have sub : S ⊆ Ico j (j+slots (bits M)) := by
    intro i m
    obtain ⟨_,x,X⟩ := mem_filter.mp (show i ∈ times M H z from m)
    exact mem_Ico.mpr ⟨min'_le _ _ m,near (ratio w v X Y) (line w X).1 (line w Y).1⟩
  exact (card_le_card sub).trans (by simp)

theorem point (w : Window M H) (v : z ∈ targets H) :
    ((cell M H z) \ LoadMask.except M).card * H ≤ coeff (bits M) * M := by
  have sub : cell M H z \ LoadMask.except M ⊆ (times M H z).biUnion (band M H z) := by
    intro x a
    obtain ⟨g,e⟩ := mem_sdiff.mp a
    obtain ⟨q,i,d,b⟩ := mem_filter.mp g
    have h : x ∈ band M H z i := mem_filter.mpr ⟨q,e,b⟩
    unfold limit at d
    exact mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr (by omega),x,h⟩,h⟩
  apply le_trans (Nat.mul_le_mul_right H ((card_le_card sub).trans card_biUnion_le))
  rw [sum_mul]
  apply le_trans (sum_le_sum (fun i _ => width w v i))
  rw [sum_const,smul_eq_mul,←mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (narrow w v))
#print axioms point
end
end LoadFiber
