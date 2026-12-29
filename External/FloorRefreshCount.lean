import FloorRefreshTail

namespace FloorRefresh
open Finset Clock24 CrossScale FloorWord RecordAntichain Classical
noncomputable section
variable {r k H j n : ℕ} {A : Finset ℕ} {P : ℕ → Prop}

def mass (P : ℕ → Prop) (k m : ℕ) := ∑ z ∈ window P k m, (1:ℝ)/z

theorem charge {M : ℝ} {F : ℕ → ℕ → Prop} [DecidableRel F]
    (a : ∀ b ∈ A, b%2=1 ∧ b%3≠0)
    (w : ∀ b ∈ A, r ≤ ((range (n+1)).filter (F b)).card)
    (g : ∀ b ∈ A, ∀ j, F b j → peak b j ∧ 4 ≤ run b j)
    (p : ∀ j ≤ n, ∀ Z : Finset ℕ, (∀ z ∈ Z, ∃ b ∈ A, F b j ∧ run b j=z) →
      (∑ z ∈ Z, (1:ℝ)/z) ≤ M) :
    (r:ℝ) * (∑ b ∈ A, (1:ℝ)/b) ≤ ((n:ℝ)+1)*(2*C*M) := by
  rw [mul_sum]
  apply le_trans (b:=∑ b ∈ A, ∑ i ∈ range (n+1), if F b i then (1:ℝ)/b else 0)
  · apply sum_le_sum
    intro b hb
    rw [←sum_filter,sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast w b hb) (by positivity)
  rw [sum_comm]
  apply le_trans (b:=∑ _i ∈ range (n+1), 2*C*M)
  · apply sum_le_sum
    intro i hi
    rw [←sum_filter]
    let B := A.filter fun b => F b i
    let f := fun b => run b i
    have e (z) (hz : z ∈ B.image f) : ∃ b ∈ A, F b i ∧ run b i=z := by
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hz
      exact ⟨b,(mem_filter.mp hb).1,(mem_filter.mp hb).2,rfl⟩
    have cp := C_pos
    apply le_trans _ (mul_le_mul_of_nonneg_left (p i
      (Nat.le_of_lt_succ (mem_range.mp hi)) _ e) (by positivity : 0 ≤ 2*C))
    rw [←sum_fiberwise_of_maps_to (g:=f) (t:=B.image f)
      (fun b hb => mem_image_of_mem _ hb),mul_sum]
    apply sum_le_sum
    intro z hz
    obtain ⟨b,hb,q,rfl⟩ := e z hz
    apply FloorColor.fiber (j:=i) (g b hb i q).2
    intro c hc
    obtain ⟨m,v⟩ := mem_filter.mp hc
    obtain ⟨x,y⟩ := mem_filter.mp m
    exact ⟨(a c x).1,(a c x).2,v,(g c x i y).1⟩
  simp

theorem normal (l : 96*r+3≤k) (d : k≤H) (p : 0<r)
    (q : ∀ b ∈ A, b%2=1 ∧ b%3≠0 ∧ (∀ i≤10*H, P (run b i)) ∧
      ∃ t ≤ 8*H, peak b t ∧ FloorColor.admissible P k (run b t) ∧
        ¬exception k r (run b t)) :
    (∑ b ∈ A, (1:ℝ)/b) ≤ 2*C*((9*H+1)*mass P k (96*r)/r) := by
  let F (b j : ℕ) := peak b j ∧ run b j ∈ window P k (96*r)
  have w (b) (hb : b ∈ A) : r ≤ ((range (9*H+1)).filter (F b)).card := by
    obtain ⟨_,_,v,t,e,s,a,h⟩ := q b hb
    have hi : run b t < 2^(k+96*r) := lt_of_not_ge (fun y => h (.inl y))
    have u : odds (run b t) (96*r) ≤ 50*r := le_of_not_gt (fun y => h (.inr y))
    apply (records s u).trans
    apply card_le_card
    intro j hj
    obtain ⟨g,f⟩ := mem_filter.mp hj
    obtain ⟨x,y⟩ := spread l d e a.1 hi v g
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),peak_of_fresh f,y⟩
  have g (b) (_ : b ∈ A) (j) (x : F b j) : peak b j ∧ 4≤run b j :=
    ⟨x.1,(Nat.pow_le_pow_right (by decide : 0<2)
      (by omega : 2 ≤ k-96*r-1)).trans (mem_Ico.mp (mem_filter.mp x.2).1).1⟩
  have m := charge (n:=9*H) (r:=r) (M:=mass P k (96*r)) (F:=F) (fun b hb =>
    ⟨(q b hb).1,(q b hb).2.1⟩) w g (by
      intro i _ Z z
      apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
      intro y hy
      obtain ⟨b,_,x,rfl⟩ := z y hy
      exact x.2)
  push_cast at m
  rw [←mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith only [m]

theorem exceptional (l : 96*r+3≤k)
    (q : ∀ b ∈ A, b%2=1 ∧ b%3≠0 ∧
      ∃ t ≤ 8*H, peak b t ∧ FloorColor.admissible P k (run b t) ∧
        exception k r (run b t)) :
    (∑ b ∈ A, (1:ℝ)/b) ≤ 2*C*((8*H+1)*cost r) := by
  let F (b j : ℕ) := peak b j ∧ FloorColor.admissible P k (run b j) ∧ exception k r (run b j)
  have w (b) (hb : b ∈ A) : 1 ≤ ((range (8*H+1)).filter (F b)).card := by
    obtain ⟨_,_,t,m,v⟩ := q b hb
    exact card_pos.mpr ⟨t,mem_filter.mpr ⟨mem_range.mpr (by omega),v⟩⟩
  have g (b) (_ : b ∈ A) (j) (x : F b j) : peak b j ∧ 4≤run b j :=
    ⟨x.1,FloorColor.small (by omega) x.2.1⟩
  have m := charge (n:=8*H) (r:=1) (M:=cost r) (F:=F) (fun b hb =>
    ⟨(q b hb).1,(q b hb).2.1⟩) w g (by
      intro i _ Z z
      apply tail (P:=P) l
      intro y hy
      obtain ⟨b,_,x,rfl⟩ := z y hy
      exact x.2)
  push_cast at m
  linarith only [m]

theorem total (l : 96*r+3≤k) (d : k≤H) (p : 0<r)
    (q : ∀ b ∈ A, 2^k≤b ∧ b<2^(H+1) ∧ b%2=1 ∧ b%3≠0 ∧ ∀ i≤10*H, P (run b i)) :
    (∑ b ∈ A, (1:ℝ)/b) ≤ 2*C*((8*H+1)*cost r+(9*H+1)*mass P k (96*r)/r) := by
  have pick (b) (hb : b ∈ A) := FloorColor.cut (by omega : 3≤k) (q b hb).1
    (q b hb).2.1 (q b hb).2.2.1 (q b hb).2.2.2.2
  choose! t f using pick
  rw [←sum_filter_add_sum_filter_not A (fun b => exception k r (run b (t b))),mul_add]
  apply add_le_add
  · apply exceptional (P:=P) l
    intro b hb
    obtain ⟨m,e⟩ := mem_filter.mp hb
    obtain ⟨_,_,o,v,_⟩ := q b m
    exact ⟨o,v,t b,(f b m).1,(f b m).2.1,(f b m).2.2,e⟩
  apply normal l d p
  intro b hb
  obtain ⟨m,e⟩ := mem_filter.mp hb
  obtain ⟨_,_,o,v,w⟩ := q b m
  exact ⟨o,v,w,t b,(f b m).1,(f b m).2.1,(f b m).2.2,e⟩

#print axioms charge
#print axioms normal
#print axioms exceptional
#print axioms total
end
end FloorRefresh
