-- Lean 4.30.0-rc2. Clock separation on the very same keep sources.
import StripSigned
namespace StripLockGap
open StripActive StripClockCost IslandRestart IslandLadderLog CrossScale Clock24
open StripSigned AdjacentSmall GuardRunStack PrimitiveRoots WordCover ChargeLanding
noncomputable section

def exception (W : ℕ → ℕ) (h x : ℕ) := occurred W 0 h x ∨ occurred W 1 h x

theorem paid {a b : ℕ} (l : 4*b<a) :
    Summable (rate (exception (ActiveWalk.window a b))) := by
  apply Summable.of_nonneg_of_le (fun h => by unfold rate;positivity) _
    ((StripActive.power l 0).add (StripActive.power l 1))
  intro h
  unfold rate
  rw [← add_div,← Nat.cast_add]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply le_trans (GuardRunPack.split _ (occurred (ActiveWalk.window a b) 0 h) _)
  apply Nat.add_le_add_left
  unfold tally;apply HubVariance.mono
  intro x _
  by_cases g : exception (ActiveWalk.window a b) h x ∧ ¬occurred (ActiveWalk.window a b) 0 h x
  · simp [bit,g,g.1.resolve_left g.2]
  simp [bit,g]

theorem order {D x X i j : ℕ} (g : First D x i) (f : First D X j) (l : i≤j) :
    odds x i ≤ odds X i ∧ 19*(odds X j-odds x i)≤12*((j-i)+1) := by
  have m := StripSource.order g f l
  constructor
  · rcases eq_or_lt_of_le l with rfl|q
    · exact m
    by_contra! w
    exact f.2 i q ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_right
      (by decide : 0<3) w.le)).trans g.1)
  have v := (StripSource.form g f l).1
  have y := Nat.pow_le_pow_left v 12
  rw [← pow_mul,← pow_mul,mul_comm _ 12,pow_mul 3] at y
  have z := (Nat.pow_le_pow_left (by decide : 2^19≤3^12) (odds X j-odds x i)).trans y
  rw [← pow_mul] at z
  have := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp z
  omega

theorem separation {W : ℕ → ℕ} {h x i j : ℕ} (l : 2^128≤h) (q : keep h x)
    (z : ¬exception W h x) (g : First (h/8) x i) (f : First (h/8) (x+1) j) :
    max i j + 6*step h≤h ∧
    W (min i j)<gap x (min i j) ∧
    19*(W (min i j)+1)≤12*(max i j-min i j+1) := by
  have r := earlier l (fun b => q.1.2 (.inl b)) g rfl
  have t := earlier l (fun b => q.1.2 (.inr b)) f rfl
  have p : diff x := fun e => q.1.1.2.2 (e.mp q.1.1.2.1)
  refine ⟨by omega,?_⟩
  rcases le_total i j with a|a
  · rw [min_eq_left a,max_eq_right a]
    have u := large (K:=W) (j:=0) p (by omega : i≤h) g (fun e => z (.inl e))
    refine ⟨u,?_⟩
    have := order g f a
    have b := splitOdds (x+1) i (j-i)
    rw [Nat.add_sub_of_le a] at b
    unfold gap at u;omega
  rw [min_eq_right a,max_eq_left a]
  have u := large (K:=W) (j:=1) p (by omega : j≤h) f (fun e => z (.inr e))
  refine ⟨u,?_⟩
  have := order f g a
  have b := splitOdds x j (i-j)
  rw [Nat.add_sub_of_le a] at b
  unfold gap at u;omega

theorem mono (a b : ℕ) {s t : ℕ} (l : s≤t) :
    ActiveWalk.window a b s ≤ ActiveWalk.window a b t := by
  apply Nat.pow_le_pow_right (by decide : 0<2)
  apply Nat.div_le_div_right
  apply Nat.mul_le_mul_left
  by_cases v : s=0
  · simp [v]
  exact (Nat.le_log2 (by omega : t≠0)).mpr ((Nat.log2_self_le v).trans l)

theorem bound {a b h x : ℕ} (l : 2^128≤h) (q : keep h x)
    (z : ¬exception (ActiveWalk.window a b) h x) :
    ∃ i j, First (h/8) x i ∧ First (h/8) (x+1) j ∧ max i j+6*step h≤h ∧
      19*(ActiveWalk.window a b (h/8)+1)≤12*(max i j-min i j+1) ∧
      ActiveWalk.window a b (h/8)<max i j-min i j := by
  have c := StripSpan.small l
  have p : 0<step h := Nat.mul_pos (by decide : 0<32768) (Nat.succ_pos _)
  have m : h/8+7*step h≤h := by omega
  obtain ⟨i,_,u⟩ := IslandLadderPort.ceiling (x:=x) (fun e => q.1.2 (.inl e)) p m
  obtain ⟨j,_,v⟩ := IslandLadderPort.ceiling (x:=x+1) (fun e => q.1.2 (.inr e)) p m
  obtain ⟨e,_,s⟩ := separation l q z u v
  have w := mono a b (le_min (StripSigned.floor u) (StripSigned.floor v))
  exact ⟨i,j,u,v,e,by omega,by omega⟩
#print axioms paid
#print axioms separation
#print axioms bound
end
end StripLockGap
