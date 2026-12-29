-- Lean 4.30-rc2. Arithmetic profile, unconditional. No assumption of different convergence labels.
import GuardArmFilter
import IslandNineBand
import ActivePower
namespace GuardArmNine
open CrossScale Clock24 AdjacentSmall GuardRunStack GuardArmFilter GateTest

def R (a b h : ℕ) := ActiveWalk.window a b (h+1)

theorem control {a b : ℕ} (v : 9*b<a)
    (M : ℕ → ℕ) (Z : ℕ → ℕ → ℕ) (room : ∀ h, M h≤2^(h/4)) :
    ¬Summable (rate (Full (IslandNineBand.Q (R a b)) M Z)) :=
  GuardArmFilter.transfer _ (fun _ _ p => p.1)
    (IslandNineBand.deep _ (ActiveWalk.shiftedPower v)) M Z room

theorem unequal {x H K u v : ℕ} (l : 2^H≤x)
    (g : K<gap x H) (s : u+v<K) :
    run x (H+u) ≠ run (x+1) (H+v) := by
  have p := Nat.lt_of_lt_of_le (Nat.two_pow_pos H) l
  unfold gap at g
  intro e
  by_cases b : odds x H≤odds (x+1) H
  · have w := AdjacentBand.skew (r:=1) (i:=u) (j:=v) l (Nat.le_refl x) (by omega)
      (by omega : x≤x+1) (by omega)
    have := GateTest.pos x (H+u) p
    rw [← e,pow_one] at w;omega
  have w := AdjacentBand.skew (r:=1) (i:=v) (j:=u) l (by omega : x≤x+1) (by omega)
    (Nat.le_refl x) (by omega)
  have := GateTest.pos x (H+u) p
  rw [← e,pow_one] at w;omega

def debt (H i j : ℕ) := (i-j)+(j-i)+2*(min i j-H)

theorem delay {x H K i j : ℕ} (l : 2^H≤x) (g : K<gap x H)
    (e : run x i=run (x+1) j) : K≤debt H i j := by
  let d := H-min i j
  have a : H≤ i+d := by unfold d;omega
  have b : H≤j+d := by unfold d;omega
  have w : run x (H+(i+d-H))=run (x+1) (H+(j+d-H)) := by
    rw [Nat.add_sub_of_le a,Nat.add_sub_of_le b,shifted,shifted (x+1),e]
  apply Nat.le_of_not_gt
  intro u
  exact unequal l g (by unfold debt at u;unfold d;omega : (i+d-H)+(j+d-H)<K) w

theorem both {a b M Z h t} (p : Full (IslandNineBand.Q (R a b)) M Z h t) :
    run (2*t) 9=run (2*t+2) 9 ∧
    ∀ i j, debt (h+1) i j<R a b h →
      run (2*t) i ≠ run (2*t+1) j ∧ run (2*t+1) i ≠ run (2*t+2) j := by
  have q : IslandNineBand.Q (R a b) h t := p.1.1.1.1.1.1.1.1
  have l := q.1
  obtain ⟨f,g⟩ := q.2.2.2.2.1
  have x : 2^(h+1)≤2*t := by rw [pow_succ];omega
  exact ⟨q.2.2.1,fun _ _ d => ⟨fun e => Nat.not_lt_of_ge (delay x f e) d,
    fun e => Nat.not_lt_of_ge (delay (by omega : 2^(h+1)≤2*t+1) g e) d⟩⟩

#print axioms control
#print axioms both
end GuardArmNine
