import FloorRefreshCount

/-! Require the label only up to the first exit through the lower edge
of the charging window. No condition is imposed on subsequent returns. -/
namespace FloorRefresh
open Finset Clock24 CrossScale FloorWord RecordAntichain Classical
noncomputable section
variable {r k H h j b m : ℕ} {A : Finset ℕ} {P : ℕ → Prop}

theorem history {t : ℕ} (l : m+3 ≤ k) (a : k ≤ h) (c : t ≤ 8*h)
    (f : ∀ i ≤ t, 2^(k-1) ≤ run b i)
    (q : ∀ i ≤ 10*h, (∀ j ≤ i, 2^(k-1-m) ≤ run b j) → P (run b i)) :
    ∀ i ≤ t+m, P (run b i) := by
  intro i hi
  apply q i (by omega)
  intro j hj
  by_cases u : j ≤ t
  · exact (Nat.pow_le_pow_right (by decide : 0<2) (by omega : k-1-m≤k-1)).trans (f j u)
  have y := (speed (run b t) (j-t)).1
  rw [←shifted,Nat.add_sub_of_le (by omega : t≤j)] at y
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos m)
  rw [←pow_add,show m+(k-1-m)=k-1 by omega]
  exact (f t le_rfl).trans (y.trans (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right (by decide : 0<2) (by omega : j-t≤m))))

theorem localCut (l : m+3≤k) (d : k≤h) (v₀ : 2^k ≤ b) (n : b<2^(h+1)) (o : b%2=1)
    (q : ∀ i ≤ 10*h, (∀ j ≤ i, 2^(k-1-m) ≤ run b j) → P (run b i)) :
    ∃ t ≤ 8*h, FloorWord.peak b t ∧ (∀ i ≤ t+m, P (run b i)) ∧ FloorColor.admissible P k (run b t) := by
  obtain ⟨s,j,f,g⟩ := FloorColor.stop (by omega : 3≤k) v₀ h
  obtain ⟨t,v,p,r⟩ := FloorRestart.peak b s
  have w := f t v
  have c := FloorWord.clock ((Nat.pow_le_pow_right (by decide : 0<2)
    (by omega : 2≤k-1)).trans w) o rfl p (by rwa [←pow_succ'])
  have h₁ := history l d c (fun i hi => f i (hi.trans v)) q
  refine ⟨t,c,p,h₁,w,h₁ t (by omega),fun i hi => r i ?_⟩
  have ne := ((Nat.two_pow_pos _).trans_le w).ne'
  rcases g with e|e
  · by_cases d : k≤(run b t).log2
    · have u := Nat.log2_self_le ne
      rw [←Nat.add_sub_of_le d] at u
      have y := FloorFar.duration (k:=k) (r:=s-t) u (by rwa [←shifted,Nat.add_sub_of_le v])
      omega
    omega
  have u : run b t < 2^(h+2) := by
    have y := FloorDeadline.upper o p
    have z : 2 ≤ 2^(h+1) := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 1≤h+1)
    rw [show h+2=h+1+1 by omega,pow_succ]
    omega
  have := (Nat.log2_lt ne).mpr u
  omega

theorem windowRange (w : b ∈ window P k m) : b ∈ Ico (2^(k-m-1)) (2^(k+2*m)) :=
  (mem_filter.mp w).1

theorem localNormal (l : 96*r+3≤k) (d : k≤H) (p : 0<r)
    (q : ∀ b ∈ A, b%2=1 ∧ b%3≠0 ∧
      ∃ t ≤ 8*H, peak b t ∧ (∀ i ≤ t+96*r, P (run b i)) ∧ FloorColor.admissible P k (run b t) ∧
        ¬exception k r (run b t)) :
    (∑ b ∈ A, (1:ℝ)/b) ≤ 2*C*((9*H+1)*mass P k (96*r)/r) := by
  let F (b j : ℕ) := peak b j ∧ run b j ∈ window P k (96*r)
  have w (b) (hb : b ∈ A) : r ≤ ((range (9*H+1)).filter (F b)).card := by
    obtain ⟨_,_,t,e,s,v,a,h⟩ := q b hb
    have hi : run b t < 2^(k+96*r) := lt_of_not_ge (fun y => h (.inl y))
    have u : odds (run b t) (96*r) ≤ 50*r := le_of_not_gt (fun y => h (.inr y))
    apply (records s u).trans
    apply card_le_card
    intro j hj
    obtain ⟨g,f⟩ := mem_filter.mp hj
    obtain ⟨x,y⟩ := spread (P:=fun _ => True) l d e a.1 hi (fun _ _ => trivial) g
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),peak_of_fresh f,mem_filter.mpr ⟨windowRange y,v j (mem_Ioc.mp g).2⟩⟩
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

theorem localTotal (l : 96*r+3≤k) (d : k≤H) (p : 0<r)
    (q : ∀ b ∈ A, 2^k≤b ∧ b<2^(H+1) ∧ b%2=1 ∧ b%3≠0 ∧ ∀ i ≤ 10*H, (∀ j ≤ i, 2^(k-1-96*r) ≤ run b j) → P (run b i)) :
    (∑ b ∈ A, (1:ℝ)/b) ≤ 2*C*((8*H+1)*cost r+(9*H+1)*mass P k (96*r)/r) := by
  have pick (b) (hb : b ∈ A) := localCut l d (q b hb).1
    (q b hb).2.1 (q b hb).2.2.1 (q b hb).2.2.2.2
  choose! t f using pick
  rw [←sum_filter_add_sum_filter_not A (fun b => exception k r (run b (t b))),mul_add]
  apply add_le_add
  · apply exceptional (P:=P) l
    intro b hb
    obtain ⟨m,e⟩ := mem_filter.mp hb
    obtain ⟨_,_,o,v,_⟩ := q b m
    exact ⟨o,v,t b,(f b m).1,(f b m).2.1,(f b m).2.2.2,e⟩
  apply localNormal l d p
  intro b hb
  obtain ⟨m,e⟩ := mem_filter.mp hb
  obtain ⟨_,_,o,v,_⟩ := q b m
  exact ⟨o,v,t b,(f b m).1,(f b m).2.1,(f b m).2.2.1,(f b m).2.2.2,e⟩


#print axioms history
#print axioms localCut
#print axioms localTotal
end
end FloorRefresh
