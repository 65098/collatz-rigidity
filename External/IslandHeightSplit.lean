-- Lean 4.30.0-rc2. One dichotomy on the whole strip.
import IslandHeightStrip
namespace IslandHeightSplit
open IslandHeightStrip IslandHeightSeries IslandHeight CrossScale Clock24
open ActiveWalk AdjacentSmall PrimitiveRoots WordCover Classical

def Switch (a b h x : ℕ) := 2^h≤x ∧ 2≤x ∧
  run x (start a b h)≠run (x+1) (start a b h) ∧ run x h=run (x+1) h

theorem charge {a b h x : ℕ} (l : 4*b<a) (v : 2≤h) (p : Switch a b h x) :
    let n := start a b h
    active (window a b n) n (x%2^n) := by
  obtain ⟨q,k,e,g⟩ := p
  have o : odds x h=odds (x+1) h := by
    by_contra w
    have := cost (D:=0) q k le_rfl (by unfold Close;omega) w
    have := Nat.two_pow_pos (odds x h)
    omega
  refine ⟨SummitResidue.project e,?_⟩
  dsimp only
  rw [← ActiveExit.periodic]
  obtain ⟨_,r,s⟩ := key l v
  have u : start a b h≤h := by omega
  have := monoOdds x _ _ u
  have := monoOdds (x+1) _ _ u
  have := remain x _ _ u
  have := remain (x+1) _ _ u
  unfold gap;omega
theorem bound {a b h : ℕ} (l : 4*b<a) (v : 2≤h) :
    GuardRunStack.rate (Switch a b) h ≤
      2*ActiveWalk.rate (window a b (start a b h)) (start a b h) := by
  let n := start a b h
  let R := window a b n
  have z : 2*2^h=2^(widthAt a b h+1)*2^n := by
    rw [← pow_add,← pow_succ' 2 h]
    have := (key l v).2.1
    unfold n
    congr 1;omega
  have c : tally (Switch a b h) (2*2^h)≤2^(widthAt a b h+1)*tally (active R n) (2^n) := by
    rw [z,← repeatCount _ _ (Nat.two_pow_pos _)]
    apply HubVariance.mono
    intro i _
    by_cases e : Switch a b h i
    · have q : active R n (i%2^n) := charge l v e
      simp [bit,e,q]
    simp [bit,e]
  unfold GuardRunStack.rate ActiveWalk.rate
  apply le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr c) (by positivity : 0<(2:ℝ)^h).le)
  push_cast
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  have d : (2:ℝ)^(widthAt a b h+1)*2^n=2*2^h := by exact_mod_cast z.symm
  change _ ≤ 2*(tally (active R n) (2^n):ℝ)*2^h
  exact le_of_eq (by rw [mul_right_comm,d];ring)

theorem switchPaid {a b : ℕ} (l : 4*b<a) :
    Summable (GuardRunStack.rate (Switch a b)) := by
  let f : Fin 2 × ℕ → ℝ := fun p => 2*ActiveWalk.rate (window a b p.2) p.2
  have s : Summable f := by
    apply (summable_prod_of_nonneg (f:=f) (by intro p;unfold f ActiveWalk.rate;positivity)).mpr
    exact ⟨fun _ => (ActiveWalk.Sharp.power l).mul_left 2, Summable.of_finite⟩
  apply (summable_nat_add_iff 2).mp
  apply Summable.of_nonneg_of_le (fun h => by unfold GuardRunStack.rate;positivity) _
    (s.comp_injective (inj l))
  exact fun i => bound l (by omega : 2≤ i+2)
#print axioms switchPaid

def Uniform (a b : ℕ) (D : ℕ → ℕ) (h x : ℕ) :=
    (∀ t, start a b h≤t → t≤h → run x t=run (x+1) t) ∨
    (∀ t, start a b h≤t → t≤h → ¬Close x t (D h))

theorem dichotomy {a b h x : ℕ} {D : ℕ → ℕ} (u : 2^h≤x) (v : 2≤x)
    (p : ¬Switch a b h x) (q : ¬Small a b D h x) : Uniform a b D h x := by
  by_cases e : run x (start a b h)=run (x+1) (start a b h)
  · left
    intro t r _
    have f := nested e (t-start a b h)
    rwa [Nat.add_sub_of_le r] at f
  right
  intro t r s c
  apply q
  refine ⟨u,v,t,r,s,?_,c⟩
  intro g
  have f := nested g (h-t)
  rw [Nat.add_sub_of_le s] at f
  exact p ⟨u,v,e,f⟩
#print axioms dichotomy
end IslandHeightSplit
