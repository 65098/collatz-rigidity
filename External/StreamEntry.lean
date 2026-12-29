import StreamRare
namespace StreamEntry
open Finset Classical CrossScale Clock24 StreamClock StreamRare StreamEdge SyracuseBalance
open SyracusePair SyracuseOccupation
noncomputable section
variable {d m t y x : ℕ}

def fiber (d m t y : ℕ) := (shell d).filter fun x => odds x t=m ∧ run x t=y
def loads (d m y : ℕ) := ∑ t ∈ range (20*m+1), (fiber d m t y).card

theorem inject : ((fiber d m t y).card:ℝ) / 2^t ≤ law t m y := by
  unfold law
  apply div_le_div_of_nonneg_right _ (by positivity)
  let V := (range (2^t)).filter fun v => odds v t=m ∧ (run v t:Z m)=(y:Z m)
  have h : (fiber d m t y).card ≤ V.card := by
    apply card_le_card_of_injOn (fun x => x%2^t)
    · intro x a
      obtain ⟨_,u,rfl⟩ := mem_filter.mp a
      have f := DeepFork.shadow (x%2^t) (x/2^t) t
      rw [Nat.mod_add_div] at f
      have g : odds (x%2^t) t = m := f.1.symm.trans u
      refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (Nat.two_pow_pos _)),g,?_⟩
      rw [f.2,g,Nat.cast_add,Nat.cast_mul,show ((3^m:ℕ):Z m)=0 from ZMod.natCast_self _,zero_mul,add_zero]
    intro x a z b e
    exact NearColumns.unique (x:=x) (y:=z) (t:=t) e
      ((mem_filter.mp a).2.2.trans (mem_filter.mp b).2.2.symm)
  have e : (V.card:ℝ) = ∑ v ∈ range (2^t), hit m y (odds v t) (run v t) := by
    unfold hit V
    rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rw [←e];exact_mod_cast h

theorem charge (w : t ≤ d) :
    (fiber d m t y).card * (y:ℝ) / 2^d ≤ 4*3^m*law t m y := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (inject (d:=d) (m:=m) (t:=t) (y:=y))
    (by positivity : (0:ℝ) ≤ 4*3^m))
  rcases (fiber d m t y).eq_empty_or_nonempty with g|⟨x,v⟩
  · simp [g]
  obtain ⟨u,e,rfl⟩ := mem_filter.mp v
  have l : run x t * 2^t ≤ 4*3^m*2^d := by
    have a := (mem_Ico.mp u).2
    rw [pow_succ] at a
    have b := IslandPortRatioFutureDrop.affine x t
    rw [e] at b
    have j := Nat.pow_le_pow_right (by decide : 0<2) w
    linarith only [b,Nat.mul_le_mul_left (3^m) (show x+2^t ≤ 4*2^d by omega),Nat.zero_le (3^m)]
  rw [←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  have f : (run x t:ℝ)*2^t ≤ 4*3^m*2^d := by exact_mod_cast l
  linarith only [mul_le_mul_of_nonneg_left f (Nat.cast_nonneg (α:=ℝ) (fiber d m t (run x t)).card)]

theorem price (a : 20*m ≤ d) (p : 0<y) : (loads d m y:ℝ)/2^d ≤ 8*localMass m y := by
  have w := sum_le_sum (s:=range (20*m+1)) (fun t v => charge (m:=m) (y:=y) (d:=d)
    (show t≤d by have := mem_range.mp v;omega))
  rw [←sum_div,←sum_mul,←mul_sum] at w
  have u := w.trans (mul_le_mul_of_nonneg_left (bound (20*m+1) m y)
    (by positivity : (0:ℝ) ≤ 4*3^m))
  unfold localMass rho loads
  rw [←mul_div_assoc,le_div_iff₀ (by positivity)]
  push_cast
  rw [div_mul_eq_mul_div]
  linarith only [u]

theorem clock (v : m ≤ odds x t) : ∃ i ≤ t, odds x i=m := by
  induction t with
  | zero => exact ⟨0,le_rfl,le_antisymm (show odds x 0 ≤ m from Nat.zero_le _) v⟩
  | succ t ih =>
    by_cases h : m ≤ odds x t
    · obtain ⟨i,j,e⟩ := ih h
      exact ⟨i,by omega,e⟩
    rw [odds] at v
    exact ⟨t+1,le_rfl,by rw [odds];omega⟩
#print axioms price
end
end StreamEntry
