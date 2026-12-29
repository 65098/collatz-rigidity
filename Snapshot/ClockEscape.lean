import Proofs.CentralSupport
import MovingCeiling
import AncestorPressure
namespace ClockEscape
open CrossScale Clock24 ChargeLanding ClockProgress MovingCeiling CentralSupport
open WordCover WordClasses OddCharge FoldShell
open Classical

-- Signed D at most J. The definition includes all the negative offsets.
def Short (x J b : Nat) := ∃ a t, run b a=run x t ∧ a≤t+J

theorem smallBefore {y d i : Nat} (h : 2^d≤y) (p : i≤d) :
    2^odds y d ≤ run y i := by
  have u := AncestorPressure.inverseBound y i
  have a : odds y d ≤ odds y i + (d-i) := by
    have b := Competition.oddsBound (run y i) (d-i)
    have g := splitOdds y i (d-i)
    rw [Nat.add_sub_of_le p] at g
    omega
  apply Nat.le_of_mul_le_mul_left _ (show 0<2^i from Nat.pow_pos (by decide))
  refine Nat.le_trans ?_ u
  calc
    _ ≤ 2^i * 2^(odds y i + (d-i)) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) a)
    _ = 2^odds y i * 2^d := by rw [Nat.pow_add,Nat.mul_left_comm,← Nat.pow_add,Nat.add_sub_of_le p]
    _ ≤ _ := Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) h

theorem escape {x : Nat} (free : Free x) (J B : Nat) :
    ∃ M, ∀ y d, 2^d≤y → M≤odds y d → Short x J (run y d) → Avoid B y := by
  obtain ⟨U,c⟩ := bounded x B
  refine ⟨2^(U+J)*B+B+1,?_⟩
  intro y d hy hs p i
  obtain ⟨a,t,e,l⟩ := p
  rw [← shifted] at e
  have g : odds y d < 2^odds y d := Nat.lt_two_pow_self
  by_cases h : i≤d
  · have := smallBefore hy h; omega
  apply Nat.lt_of_not_ge
  intro r
  have v : Basin x (run y i) := by
    refine ⟨d+a,t+i,?_⟩
    rw [← shifted, Nat.add_comm i,shifted y (d+a),e,← shifted]
  obtain ⟨b,u,f,z⟩ := c _ r v
  rw [← shifted] at z
  have := (SpineShift.lock free e z).1
  have m : i-d≤U+J := by omega
  have w := AncestorPressure.inverseBound (run y d) (i-d)
  rw [← shifted,Nat.add_sub_of_le (by omega : d≤i)] at w
  have q := Nat.le_trans (Nat.le_mul_of_pos_left (run y d)
    (show 0<3^odds (run y d) (i-d) from Nat.pow_pos (by decide))) w
  have n := Nat.le_trans q (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) m) r)
  have := smallBefore hy (Nat.le_refl d)
  omega

noncomputable def outside (x J c d : Nat) (k : Key) :=
  if Short x J k.1 then 0 else center c d k

theorem residual {x J c d B M : Nat} (p : 0<d)
    (large : ∀ s, cost d s ≤ 2*c*d → M≤s)
    (cut : ∀ y n, 2^n≤y → M≤odds y n → Short x J (run y n) → Avoid B y)
    (h : 2^d ≤ c * sum live (2^d) (2^d))
    (few : 4*c*sum (fun y => bit (Avoid B y)) (2^d) (2^d) ≤ 2^d) :
    3^d ≤ (51*(4*c))^3 * weight d (2^d) (outside x J c d) := by
  have a : count d (2^d) (center c d) ≤ count d (2^d) (outside x J c d) +
      sum (fun y => bit (Avoid B y)) (2^d) (2^d) := by
    unfold count sum
    rw [← TripleAverage.add]
    apply HubVariance.mono
    intro i _
    have g := centerBound c d (key d (2^d+i))
    unfold outside
    split
    · rename_i e
      by_cases q : cost d (odds (2^d+i) d) ≤ 2*c*d
      · have v := cut (2^d+i) d (by omega) (large _ q) e
        simpa [bit,v] using g
      · simp [center,key,q]
    · omega
  have t := Nat.mul_le_mul_left (4*c) a
  rw [Nat.mul_add] at t
  have r := concentration c d (2^d) p h
  have w : 2^d ≤ 4*c*count d (2^d) (outside x J c d) := by
    rw [show 4*c=2*(2*c) by omega,Nat.mul_assoc,Nat.mul_assoc 2 (2*c),Nat.mul_assoc 2 (2*c)] at t
    rw [show 4*c=2*(2*c) by omega,Nat.mul_assoc] at few ⊢
    omega
  have u := uniform d (2^d) (51*(4*c)) (outside x J c d)
    (fun k => by unfold outside; split; · omega
                 exact centerBound _ _ _)
  have v := Nat.mul_le_mul_left (51*3^d) w
  rw [← Nat.mul_assoc,Nat.mul_right_comm 51 (3^d) (4*c)] at v
  have m := Nat.le_trans v u
  rw [Nat.add_mul, Nat.mul_assoc 50, Nat.mul_assoc 51] at m
  apply Nat.le_of_mul_le_mul_right _ (show 0<2^d from Nat.pow_pos (by decide))
  omega
#print axioms escape
#print axioms residual
end ClockEscape

namespace ClockEscape
open CrossScale Clock24 ChargeLanding ClockProgress MovingCeiling CentralSupport
open WordCover WordClasses OddCharge FoldShell
open Classical
noncomputable def hits (x y : Nat) := bit (∃ i, run y i=x)

-- A fixed root already supplies central support far beyond the synchronous clock.
theorem rootOutside {x J d y : Nat} (free : Free x) (lo : 2^d≤y)
    (big : x < 2^odds y d ∧ 2^J*x < 3^odds y d) (e : ∃ i, run y i=x) :
    (∃ j, run (run y d) j=x) ∧ live (run y d)=1 ∧ ¬ Short x J (run y d) := by
  obtain ⟨i,p⟩ := e
  have m : d<i := by
    apply Nat.lt_of_not_ge
    intro h
    have a := smallBefore lo h
    rw [p] at a
    have := Nat.le_mul_of_pos_left x (show 0<2^J from Nat.pow_pos (by decide))
    omega
  have q : run (run y d) (i-d)=x := by rw [← shifted,Nat.add_sub_of_le (by omega),p]
  refine ⟨⟨_,q⟩,?_,?_⟩
  · have no : ¬∃ j, run (run y d) j=1 := by
      intro h
      obtain ⟨j,e⟩ := (reach _ (i-d)).mp h
      rw [q] at e
      have h1 : run x (j+2)=run x j := by rw [shifted,e];decide
      have := free _ _ h1
      omega
    simp [live,no]
  · rintro ⟨a,t,b,c⟩
    have g : run (run y d) (i-d)=run x 0 := q
    have := (SpineShift.lock free g b).1
    have k : i-d≤J := by omega
    have f := AncestorPressure.inverseBound (run y d) (i-d)
    rw [q] at f
    have u := Nat.le_trans (Nat.le_mul_of_pos_left (run y d)
      (show 0<3^odds (run y d) (i-d) from Nat.pow_pos (by decide))) f
    have v := Nat.le_trans u (Nat.mul_le_mul_right x (Nat.pow_le_pow_right (by decide) k))
    have w := Nat.le_trans (Nat.mul_le_mul_left (3^odds y d) lo) (AncestorPressure.inverseBound y d)
    rw [Nat.mul_comm (3^odds y d)] at w
    have := Nat.le_of_mul_le_mul_left w (show 0<2^d from Nat.pow_pos (by decide))
    omega

noncomputable def rooted (x J c d : Nat) (k : Key) :=
  if ∃ j, run k.1 j=x then outside x J c d k else 0

theorem rootSupport {x J c d : Nat} (free : Free x) (p : 0<d)
    (big : ∀ s, cost d s ≤ 2*c*d → x < 2^s ∧ 2^J*x < 3^s)
    (h : 2^d ≤ c * sum (hits x) (2^d) (2^d)) :
    3^d ≤ (51*(2*c))^3 * weight d (2^d) (rooted x J c d) := by
  have a : 2*c*d * sum (hits x) (2^d) (2^d) ≤
      2*c*d * count d (2^d) (rooted x J c d) +
      bill (fun i => cost d (odds (2^d+i) d)) (2^d) := by
    unfold count sum
    generalize hn : 2^d = n
    suffices ∀ m, 2*c*d * bill (fun i => hits x (n+i)) m ≤
        2*c*d * bill (fun i => rooted x J c d (key d (n+i))) m +
        bill (fun i => cost d (odds (n+i) d)) m from this n
    intro m
    induction m with
    | zero => simp [bill]
    | succ i ih =>
      rw [bill,bill,bill,Nat.mul_add,Nat.mul_add]
      by_cases e : ∃ j,run (n+i) j=x
      · have g : hits x (n+i)=1 := by simp [hits,bit,e]
        rw [g]
        by_cases k : cost d (odds (n+i) d) ≤ 2*c*d
        · obtain ⟨rr,f,r⟩ := rootOutside free (y:=n+i) (d:=d) (J:=J) (by omega) (big _ k) e
          have j : rooted x J c d (key d (n+i))=1 := by simp [rooted,outside,key,rr,r,center,k,f]
          rw [j];omega
        · omega
      · have g : hits x (n+i)=0 := by simp [hits,bit,e]
        rw [g];omega
  rw [variance,Nat.mul_comm (2*c) d,Nat.mul_assoc d (2*c),Nat.mul_assoc d (2*c)] at a
  have r := Nat.mul_le_mul_left (2*d) h
  have w : 2^d ≤ 2*c*count d (2^d) (rooted x J c d) := by
    apply Nat.le_of_mul_le_mul_left _ p
    rw [Nat.mul_comm 2 d,Nat.mul_assoc d, Nat.mul_assoc d, ← Nat.mul_assoc 2 c, Nat.mul_left_comm d 2 (2^d)] at r
    omega
  have u := uniform d (2^d) (51*(2*c)) (rooted x J c d)
    (fun k => by
      unfold rooted outside
      split
      · split
        · omega
        · exact centerBound _ _ _
      · omega)
  have v := Nat.mul_le_mul_left (51*3^d) w
  rw [← Nat.mul_assoc,Nat.mul_right_comm 51 (3^d) (2*c)] at v
  have z := Nat.le_trans v u
  rw [Nat.add_mul,Nat.mul_assoc 50,Nat.mul_assoc 51] at z
  apply Nat.le_of_mul_le_mul_right _ (show 0<2^d from Nat.pow_pos (by decide))
  omega
#print axioms rootOutside
#print axioms rootSupport
end ClockEscape

namespace ClockEscape
open CrossScale Clock24 ChargeLanding ClockProgress MovingCeiling
-- A synchronized point with deficit s cannot occur anywhere along a path
-- visiting the first t steps of the spine unless s ≤ odds x t.
theorem deficitCap {x y i t k a s : Nat} (free : Free x)
    (hit : run y i=run x t)
    (sync : run (run y k) a=run x a)
    (deficit : odds (run y k) a+s=odds x a) :
    s≤odds x t := by
  have sync' := sync
  rw [← shifted] at sync'
  have r := (SpineShift.lock free hit sync').1
  have l : k≤i := by omega
  have g : odds y k ≤ odds y i := by
    have v := splitOdds y k (i-k)
    rw [Nat.add_sub_of_le l] at v
    omega
  rw [← shifted] at sync
  have e := (SpineShift.lock free hit sync).2
  rw [splitOdds] at e
  omega
end ClockEscape

#print axioms ClockEscape.deficitCap
