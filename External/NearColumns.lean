import NearCriterion

namespace NearColumns
open Finset Classical CrossScale Clock24 NearLanding NearSites PooledSource
noncomputable section
variable {d n H k b t v x z : ℕ}

def step (t v : ℕ) := 3^odds v t
def length (d t : ℕ) := 2^(d-t)
def scale (d t v : ℕ) := step t v * length d t
def boxes (n k t v : ℕ) := (cuts n k).filter fun b =>
  scale (100*n) t v ≤ 2^b ∧ 2^b < 8*scale (100*n) t v
def col (n H k b t v : ℕ) := (sites n H k b).filter fun z =>
  z % step t v = run v t % step t v

theorem countBoxes (n k t v : ℕ) : (boxes n k t v).card ≤ 3 := by
  let S := boxes n k t v
  rcases S.eq_empty_or_nonempty with e|a
  · change S.card ≤ _
    simp [e]
  let j := S.min' a
  have l := (mem_filter.mp (show j ∈ boxes n k t v from min'_mem S a)).2.1
  have sub : S ⊆ Ico j (j+3) := by
    intro b B
    refine mem_Ico.mpr ⟨min'_le S _ B,?_⟩
    have r := (mem_filter.mp B).2.2
    apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    rw [pow_add]
    omega
  exact (card_le_card sub).trans (by rw [Nat.card_Ico];omega)

theorem form (x t : ℕ) :
    run x t = run (x%2^t) t + step t (x%2^t)*(x/2^t) := by
  have e := (DeepFork.shadow (x%2^t) (x/2^t) t).2
  rw [Nat.mod_add_div] at e
  exact e

theorem bounds (w : t ≤ d) (a : x ∈ Ico (2^d) (2^d+2^d)) :
    scale d t (x%2^t) ≤ run x t ∧ run x t < 4*scale d t (x%2^t) := by
  let v := x%2^t
  have l : v < 2^t := Nat.mod_lt _ (Nat.two_pow_pos _)
  have e : run v t ≤ 2*step t v := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos t)
    unfold step
    have f := IslandPortRatioFutureDrop.affine v t
    linarith only [f,Nat.mul_le_mul_left (3^odds v t) l.le, Nat.zero_le (3^odds v t)]
  have r : length d t * 2^t = 2^d := by unfold length;rw [←pow_add,Nat.sub_add_cancel w]
  obtain ⟨a1,a2⟩ := mem_Ico.mp a
  have lo : length d t ≤ x/2^t := (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr (r.le.trans a1)
  have hi : x/2^t < 2*length d t := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _),mul_assoc,r]
    omega
  rw [form]
  change scale d t v ≤ run v t + step t v * (x/2^t) ∧ _ < 4*scale d t v
  unfold scale
  constructor
  · exact (Nat.mul_le_mul_left _ lo).trans (Nat.le_add_left ..)
  have h : 0 < step t v := by unfold step;positivity
  have p : 1 ≤ length d t := Nat.two_pow_pos _
  change run v t + step t v * _ < _
  linarith only [e,Nat.mul_lt_mul_of_pos_left hi h,Nat.mul_le_mul_left (step t v) p]

theorem locate (w : t ≤ 100*n) (B : b ∈ cuts n k) (a : x ∈ origin n H)
    (Z : run x t ∈ sites n H k b) :
    b ∈ boxes n k t (x%2^t) ∧ run x t ∈ col n H k b t (x%2^t) := by
  obtain ⟨l,r⟩ := bounds w (mem_filter.mp a).1
  obtain ⟨p,q⟩ := mem_Icc.mp (mem_filter.mp Z).1
  have o := Nat.pow_le_pow_right (by decide : 0<2) (by omega : b ≤ b-1+1)
  rw [pow_succ] at o
  refine ⟨mem_filter.mpr ⟨B,l.trans q,by omega⟩,mem_filter.mpr ⟨Z,?_⟩⟩
  rw [form,Nat.add_mul_mod_self_left]

theorem unique {y : ℕ} (a : x%2^t = y%2^t) (h : run x t = run y t) : x=y := by
  rw [form,form y,a] at h
  have j : 0 < step t (y%2^t) := by unfold step;positivity
  have u := Nat.eq_of_mul_eq_mul_left j (Nat.add_left_cancel h)
  have r := Nat.mod_add_div x (2^t)
  rw [a,u,Nat.mod_add_div] at r
  exact r.symm
#print axioms locate
end
end NearColumns
