import FloorColorHarmonic

/-! A fresh peak for each ten units of cumulative gain. -/
namespace FloorRefresh
open Finset Clock24 CrossScale ChargeLanding FloorWord Classical
noncomputable section
variable {b t k m r j H z : ℕ} {P : ℕ → Prop}

def score (b t : ℕ) : ℤ := 10*(t:ℤ)-19*odds b t
def fresh (b t : ℕ) : Prop := ∀ i<t, score b i < score b t

theorem peak_of_fresh (a : fresh b t) : peak b t := by
  intro i h
  rcases h.eq_or_lt with rfl|q
  · exact le_rfl
  have := a i q
  unfold score at this
  omega

theorem crossing (a : peak b t) (e : score b t + 10*(j:ℤ) < score b (t+m)) :
    ∃ i, t < i ∧ i≤t+m ∧ fresh b i ∧
      score b t + 10*(j:ℤ) < score b i ∧ score b i ≤ score b t + 10*j + 10 := by
  have w : ∃ i, score b t + 10*(j:ℤ) < score b i := ⟨_,e⟩
  let i := Nat.find w
  have u : score b t + 10*(j:ℤ) < score b i := Nat.find_spec w
  have v : ∀ s < i, score b s ≤ score b t + 10*j :=
    fun s hs => le_of_not_gt (Nat.find_min w hs)
  have l : t < i := by
    by_contra! q
    have := a i q
    unfold score at u
    omega
  refine ⟨i,l,Nat.find_min' w e,fun s hs => (v s hs).trans_lt u,u,?_⟩
  have f := v (i-1) (by omega)
  have d : odds b (i-1) ≤ odds b i := by
    have y := splitOdds b (i-1) 1
    rw [Nat.sub_add_cancel (by omega : 1 ≤ i)] at y
    omega
  unfold score at *
  omega

theorem records (a : peak b t) (q : odds (run b t) (96*r) ≤ 50*r) :
    r ≤ ((Ioc t (t+96*r)).filter (fresh b)).card := by
  have g (j) (hj : j ∈ range r) : score b t + 10*(j:ℤ) < score b (t+96*r) := by
    have := mem_range.mp hj
    unfold score
    rw [splitOdds]
    omega
  choose! i v using fun j hj => crossing a (g j hj)
  have d : Set.InjOn i (range r) := by
    intro j hj k hk e
    obtain ⟨_,_,_,f,g⟩ := v j hj
    obtain ⟨_,_,_,u,w⟩ := v k hk
    rw [e] at f g
    omega
  have s : (range r).image i ⊆ (Ioc t (t+96*r)).filter (fresh b) := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    obtain ⟨l,u,p,_⟩ := v j hj
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨l,u⟩,p⟩
  simpa only [card_image_iff.mpr d,card_range] using card_le_card s

theorem speed (z i : ℕ) : z ≤ 2^i * run z i ∧ run z i ≤ 2^i*z := by
  induction i with
  | zero => simp [run]
  | succ i ih =>
    have w : run z i ≤ 2 * run z (i+1) ∧ run z (i+1) ≤ 2 * run z i := by
      rw [run.eq_2]
      unfold T
      split <;> constructor <;> omega
    rw [pow_succ]
    exact ⟨ih.1.trans (by rw [mul_assoc];exact Nat.mul_le_mul_left _ w.1),
      w.2.trans (by rw [mul_comm (2^i),mul_assoc]; exact Nat.mul_le_mul_left _ ih.2)⟩

def window (P : ℕ → Prop) (k m : ℕ) : Finset ℕ :=
  (Ico (2^(k-m-1)) (2^(k+2*m))).filter P

theorem spread (l : m+3≤k) (a : k≤H) (t₀ : t≤8*H)
    (lo : 2^(k-1) ≤ run b t) (hi : run b t < 2^(k+m))
    (w : ∀ i≤10*H, P (run b i)) (h : j ∈ Ioc t (t+m)) :
    j≤9*H ∧ run b j ∈ window P k m := by
  obtain ⟨u,v⟩ := mem_Ioc.mp h
  refine ⟨by omega,mem_filter.mpr ⟨mem_Ico.mpr ?_,w _ (by omega)⟩⟩
  have d := speed (run b t) (j-t)
  rw [←shifted,Nat.add_sub_of_le u.le] at d
  have p := Nat.pow_le_pow_right (by decide : 0<2) (by omega : j-t ≤ m)
  constructor
  · apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos m)
    rw [←pow_add,show m+(k-m-1)=k-1 by omega]
    exact lo.trans (d.1.trans (Nat.mul_le_mul_right _ p))
  apply d.2.trans_lt
  have f := Nat.mul_lt_mul_of_pos_left hi (Nat.two_pow_pos (j-t))
  rw [←pow_add] at f
  exact f.trans_le (Nat.pow_le_pow_right (by decide) (by omega))

#print axioms records
#print axioms spread
end
end FloorRefresh
