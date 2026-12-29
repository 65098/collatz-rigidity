import RapidCriterion
namespace RapidLocal
open Classical Finset FloorVisits CrossScale Clock24 RapidCut IslandPortRatioFutureTail
noncomputable section
variable {b h x y t s z r : ℕ}

def T (b : ℕ) := 1000*b+1
def bucket (b h z t s : ℕ) := (range (2^b+1)).filter fun x =>
  Landing (2^h) x z t ∧ odds x t=s
def risk (r b h : ℕ) :=
  (PortResidualMask.mask r h ×ˢ (range (T b) ×ˢ range (T b))).biUnion fun w =>
    bucket b h w.1 w.2.1 w.2.2
def lost (r b : ℕ) := (range (b+1)).biUnion (risk r b)

theorem width (l : h≤b) (u : 2^(h-1)≤z) (d : t<T b) (s : ℕ) :
    (bucket b h z t s).card ≤ 2^(b+2-h)*T b := by
  let A := bucket b h z t s
  rcases A.eq_empty_or_nonempty with e|v
  · simp [show bucket b h z t s = ∅ from e]
  let i := A.min' v
  obtain ⟨_,p,a⟩ := mem_filter.mp (show i ∈ bucket b h z t s from min'_mem A v)
  have sub : A ⊆ Ico i (i+2^(b+2-h)*T b) := by
    intro y Y
    obtain ⟨g,q,f⟩ := mem_filter.mp (show y ∈ bucket b h z t s from Y)
    have m := GuardPackSpace.line p a
    have n := GuardPackSpace.line q f
    have k : z*y ≤ z*i+y*s := by
      apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos t)
      linarith only [Nat.mul_le_mul_right y m.2,Nat.mul_le_mul_right i n.1]
    have w : 2^b ≤ z*2^(b+2-h) := by
      apply le_trans _ (Nat.mul_le_mul_right _ u)
      rw [←pow_add];exact Nat.pow_le_pow_right (by decide) (by omega)
    have o := Competition.oddsBound y t
    have c := (Nat.mul_le_mul_right s ((Nat.le_of_lt_succ (mem_range.mp g)).trans w)).trans_lt
      (Nat.mul_lt_mul_of_pos_left (by omega : s < T b) ((Nat.two_pow_pos _).trans_le w))
    refine mem_Ico.mpr ⟨min'_le _ _ Y,Nat.lt_of_mul_lt_mul_left (a:=z) ?_⟩
    linarith only [k,c]
  exact (card_le_card sub).trans (by simp)

theorem thin (r h : ℕ) :
    (PortResidualMask.mask r h).card * PortResidualMask.level r ≤ 4*(h+1)*2^h := by
  let L := PortResidualMask.level r
  have p : 0<L := by
    unfold L PortResidualMask.level PortResidualMask.fee IslandPortRatioRelayFiber.steps;positivity
  have d : (PortResidualMask.mask r h).card ≤
      ∑ t ∈ range (h+1), (bad (h+1) t L).card :=
    (card_le_card inter_subset_right).trans card_biUnion_le
  have c := Nat.mul_le_mul_right L d
  rw [sum_mul] at c
  apply (c.trans (sum_le_sum fun t u => cost (h+1) t L (mem_range.mp u).le p)).trans
  rw [sum_const,smul_eq_mul,card_range,pow_succ]
  apply le_of_eq;ring

theorem costBound (r b : ℕ) :
    (lost r b).card * PortResidualMask.level r ≤ 16*(T b)^5*2^b := by
  have f (h : ℕ) (l : h ≤ b) :
      (risk r b h).card * PortResidualMask.level r ≤ 16*(T b)^4*2^b := by
    have w : (risk r b h).card ≤
        (PortResidualMask.mask r h).card*(T b*T b)*(2^(b+2-h)*T b) := by
      apply card_biUnion_le.trans
      apply (sum_le_card_nsmul _ _ (2^(b+2-h)*T b) (fun z Z =>
        width l (mem_Icc.mp (mem_inter.mp (mem_product.mp Z).1).1).1
          (mem_range.mp (mem_product.mp (mem_product.mp Z).2).1) z.2.2)).trans
      simp [smul_eq_mul,PortResidualMask.mask]
    have d := (thin r h).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4
      (show h+1 ≤ T b by unfold T;omega)))
    have e : 2^h*2^(b+2-h)=2^b*4 := by
      rw [show 4=2^2 by decide,←pow_add,←pow_add];congr 1;omega
    apply (Nat.mul_le_mul_right _ w).trans
    linarith only [Nat.mul_le_mul_right (2^(b+2-h)*T b^3) d,
      congrArg (fun v => v*T b^4) e]
  apply (Nat.mul_le_mul_right _ (show (lost r b).card ≤
    ∑ h ∈ range (b+1), (risk r b h).card from card_biUnion_le)).trans
  rw [sum_mul]
  apply (sum_le_sum fun h m => f h (Nat.le_of_lt_succ (mem_range.mp m))).trans
  rw [sum_const,smul_eq_mul,card_range]
  exact (Nat.mul_le_mul_right _ (show b+1≤T b by unfold T;omega)).trans (by apply le_of_eq;ring)

theorem down (a : x ≤ 2^b) (e : x ∉ lost r b) :
    ∃ j ≤ 1000*b, run x j ≤ 2^bottom r := by
  suffices w : ∀ h ≤ b, (∃ i, i+1000*h ≤ 1000*b ∧ run x i ≤ 2^h) →
      ∃ j ≤ 1000*b, run x j ≤ 2^bottom r from w b le_rfl ⟨0,by omega,a⟩
  intro h
  induction h using Nat.strong_induction_on with
  | h h ih =>
    rintro l ⟨i,q,u⟩
    by_cases g : h ≤ bottom r
    · exact ⟨i,by omega,u.trans (Nat.pow_le_pow_right (by decide) g)⟩
    obtain ⟨t,v,m⟩ := FloorUnion.least (P:=fun t => run x t ≤ 2^h) ⟨i,u⟩
    have p := m i u
    by_cases z : run x t ≤ 2^(h-1)
    · exact ih (h-1) (by omega) (by omega) ⟨t,by omega,z⟩
    have c : PortResidualMask.clean r h (run x t) := by
      by_contra f
      apply e
      have y := Competition.oddsBound x t
      exact mem_biUnion.mpr ⟨h,mem_range.mpr (by omega),mem_biUnion.mpr
        ⟨(run x t,t,odds x t),mem_product.mpr ⟨PortResidualMask.test (mem_Icc.mpr
          ⟨by omega,v⟩) f,mem_product.mpr ⟨mem_range.mpr (by simp only [T];omega),
          mem_range.mpr (by simp only [T];omega)⟩⟩,mem_filter.mpr ⟨mem_range.mpr (by omega),
          ⟨rfl,v,fun j y => Nat.lt_of_not_ge (fun d => (m j d).not_gt y)⟩,rfl⟩⟩⟩
    have k := (payment (by omega : bottom r ≤ h)).1
    refine ih _ k (by omega) ⟨t+h,?_,?_⟩
    · unfold RapidCut.next;split <;> omega
    · rw [Clock24.shifted];exact descent c (by omega) v
#print axioms down
#print axioms costBound
end
end RapidLocal
