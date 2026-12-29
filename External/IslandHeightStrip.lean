-- Lean 4.30.0-rc2. A point may merge after the chosen clock, even before h.
import IslandHeightSeries
namespace IslandHeightStrip
open IslandHeightSeries IslandHeight AdjacentSmall ActiveWalk CrossScale Clock24
open GuardRunStack PrimitiveRoots Classical WordCover

def widthAt (a b h : ℕ) := window a b (h/2)
def start (a b h : ℕ) := h-widthAt a b h

theorem half {a b h : ℕ} (l : 4*b<a) (v : 2≤h) : widthAt a b h≤h/2 := by
  apply le_trans _ (Nat.log2_self_le (by omega : h/2≠0))
  apply Nat.pow_le_pow_right (by decide)
  apply Nat.div_le_of_le_mul
  exact Nat.mul_le_mul_right _ (by omega : b≤a)

theorem key {a b h : ℕ} (l : 4*b<a) (v : 2≤h) :
    h/2≤start a b h ∧ start a b h+widthAt a b h=h ∧
    widthAt a b h≤window a b (start a b h) := by
  have t := half l v
  have j : h/2≤start a b h := by unfold start;omega
  refine ⟨j,by unfold start;omega,?_⟩
  have r : (h/2).log2≤(start a b h).log2 :=
    (Nat.le_log2 (by omega)).mpr ((Nat.log2_self_le (by omega : h/2≠0)).trans j)
  exact Nat.pow_le_pow_right (by decide : 0<2) (Nat.div_le_div_right (Nat.mul_le_mul_left b r))

def tag (a b h : ℕ) : Fin 2 × ℕ :=
  (⟨((h+2)/2).log2%2,by omega⟩,start a b (h+2))

theorem inj {a b : ℕ} (l : 4*b<a) : Function.Injective (tag a b) := by
  intro i j e
  have u := congrArg (fun p : Fin 2 × ℕ => p.1.val) e
  have v := congrArg Prod.snd e
  simp only [tag] at u v
  obtain ⟨s,g,_⟩ := key l (show 2≤ i+2 by omega)
  obtain ⟨t,f,_⟩ := key l (show 2≤ j+2 by omega)
  have m (x y : ℕ) (c : 2≤x) (d : x/2≤y) :
      (x/2).log2≤(y/2).log2+1 := by
    by_contra! w
    have q := (Nat.le_log2 (by omega : x/2≠0)).mp w
    rw [pow_succ] at q
    have := Nat.lt_log2_self (n:=y/2)
    omega
  have r := m (i+2) (j+2) (by omega) (by omega)
  have z := m (j+2) (i+2) (by omega) (by omega)
  have d : ((i+2)/2).log2=((j+2)/2).log2 := by omega
  unfold widthAt window at g f
  rw [d] at g
  omega

def Equal (a b h x : ℕ) := ∃ t, start a b h≤t ∧ t≤h ∧
    run x t≠run (x+1) t ∧ odds x t=odds (x+1) t

theorem charge {a b h x : ℕ} (l : 4*b<a) (v : 2≤h) (p : Equal a b h x) :
    let n := start a b h
    active (window a b n) n (x%2^n) := by
  obtain ⟨t,u,w,e,g⟩ := p
  have d : run x (start a b h)≠run (x+1) (start a b h) := by
    intro z
    have f := nested z (t-start a b h)
    rw [Nat.add_sub_of_le u] at f
    exact e f
  refine ⟨SummitResidue.project d,?_⟩
  dsimp only
  rw [← ActiveExit.periodic]
  obtain ⟨_,r,s⟩ := key l v
  have := monoOdds x _ _ u
  have := monoOdds (x+1) _ _ u
  have := remain x _ _ u
  have := remain (x+1) _ _ u
  unfold gap;omega

theorem bound {a b h : ℕ} (l : 4*b<a) (v : 2≤h) :
    GuardRunStack.rate (Equal a b) h ≤
      2*ActiveWalk.rate (window a b (start a b h)) (start a b h) := by
  let n := start a b h
  let R := window a b n
  have z : 2*2^h=2^(widthAt a b h+1)*2^n := by
    rw [← pow_add,← pow_succ' 2 h]
    have := (key l v).2.1
    unfold n
    congr 1;omega
  have c : tally (Equal a b h) (2*2^h)≤2^(widthAt a b h+1)*tally (active R n) (2^n) := by
    rw [z,← repeatCount _ _ (Nat.two_pow_pos _)]
    apply HubVariance.mono
    intro i _
    by_cases e : Equal a b h i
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

theorem equalPaid {a b : ℕ} (l : 4*b<a) :
    Summable (GuardRunStack.rate (Equal a b)) := by
  let f : Fin 2 × ℕ → ℝ := fun p => 2*ActiveWalk.rate (window a b p.2) p.2
  have s : Summable f := by
    apply (summable_prod_of_nonneg (f:=f) (by intro p;unfold f ActiveWalk.rate;positivity)).mpr
    exact ⟨fun _ => (ActiveWalk.Sharp.power l).mul_left 2, Summable.of_finite⟩
  apply (summable_nat_add_iff 2).mp
  apply Summable.of_nonneg_of_le (fun h => by unfold GuardRunStack.rate;positivity) _
    (s.comp_injective (inj l))
  exact fun i => bound l (by omega : 2≤ i+2)
#print axioms equalPaid

def Small (a b : ℕ) (D : ℕ → ℕ) (h x : ℕ) :=
  2^h≤x ∧ 2≤x ∧ ∃ t, start a b h≤t ∧ t≤h ∧
    run x t≠run (x+1) t ∧ Close x t (D h)

theorem paidStrip {a b : ℕ} (l : 4*b<a) (D : ℕ → ℕ)
    (s : Summable (fun h => (D h:ℝ)*(3/4:ℝ)^h)) :
    Summable (GuardRunStack.rate (Small a b D)) := by
  apply Summable.of_nonneg_of_le (fun h => by unfold GuardRunStack.rate;positivity) _
    ((rare D s).add (equalPaid l))
  intro h
  unfold GuardRunStack.rate
  rw [← add_div,← Nat.cast_add]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  generalize 2*2^h=n
  unfold tally
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [OddCharge.bill,OddCharge.bill,OddCharge.bill]
    have m : bit (Small a b D h n) ≤ bit (Rare D h n)+bit (Equal a b h n) := by
      by_cases p : Small a b D h n
      · rw [bit,if_pos p]
        obtain ⟨u,v,t,g,w,e,c⟩ := p
        by_cases o : odds n t=odds (n+1) t
        · have z : Equal a b h n := ⟨t,g,w,e,o⟩
          simp [bit,z]
        have z : Rare D h n := ⟨u,v,t,w,c,o⟩
        simp [bit,z]
      simp [bit,p]
    omega

theorem geometric {a b : ℕ} (l : 4*b<a) {r : ℝ} (p : 0≤r) (q : r<4/3) :
    Summable (GuardRunStack.rate (Small a b (fun h => ⌊r^h⌋₊))) := by
  apply paidStrip l
  apply Summable.of_nonneg_of_le (fun i => by positivity) _
    (summable_geometric_of_lt_one (by positivity : 0≤r*(3/4)) (by linarith))
  intro h
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) (by positivity)
#print axioms geometric
end IslandHeightStrip
