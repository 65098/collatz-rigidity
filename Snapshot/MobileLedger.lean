import FloorRoot
import FloorVisits
import ForkCollision
import LandingTile

namespace MobileLedger
open CrossScale Clock24 ChargeLanding FloorUnion FloorVisits FloorBand
open OddCharge FoldShell WordCover WordClasses CentralSupport FloorTernary
open Classical TripleAverage HubVariance

structure Cell where
  B : Nat
  z : Nat
  t : Nat
  q : Nat

def Pay (a : Cell) (_d : Nat) (v : Key) : Prop :=
  a.B < 2^v.2 ∧ Landing a.B v.1 a.z a.t ∧ v.2 + odds v.1 a.t = a.q

theorem lift {a : Cell} {d x : Nat} (lo : 2^d≤x) (p : Pay a d (key d x)) :
    Landing a.B x a.z (d+a.t) ∧ odds x (d+a.t)=a.q := by
  change a.B<2^odds x d ∧ Landing a.B (run x d) a.z a.t ∧
    odds x d + odds (run x d) a.t=a.q at p
  obtain ⟨h,⟨e,l,r⟩,k⟩ := p
  refine ⟨⟨by rw [shifted,e],l,?_⟩,by rw [splitOdds,k]⟩
  intro j u
  by_cases b : j≤d
  · exact Nat.lt_of_lt_of_le h (FloorVisits.early lo b)
  · have f := r (j-d) (by omega)
    rwa [← shifted,Nat.add_sub_of_le (by omega)] at f

theorem tight {a : Cell} {d i j W : Nat} (h : j<2^d)
    (size : a.q*(2*2^d)<(3*a.B+4)*W)
    (p : Pay a d (key d (2^d+i))) (r : Pay a d (key d (2^d+j))) :
    j<i+W := by
  obtain ⟨⟨e,_,u⟩,o⟩ := lift (by omega) p
  obtain ⟨⟨f,_,_⟩,k⟩ := lift (by omega) r
  have l := ForkCollision.separation (e.trans f.symm) (o.trans k.symm)
    (M:=a.B) (fun n hn _ => u n hn)
  rw [o] at l
  have m := Nat.mul_le_mul_left a.q (show 2^d+j≤2*2^d by omega)
  apply Nat.lt_of_not_ge
  intro b
  have v := Nat.mul_le_mul_left (3*a.B+4) (show 2^d+i+W≤2^d+j by omega)
  rw [Nat.mul_add _ (2^d+i)] at v
  omega

theorem one (a : Cell) (d W : Nat) (size : a.q*(2*2^d)<(3*a.B+4)*W) :
    bill (fun i => bit (Pay a d (key d (2^d+i)))) (2^d) ≤ W := by
  by_cases g : ∃ i, Pay a d (key d (2^d+i))
  · obtain ⟨n,p,l⟩ := FloorUnion.least g
    apply FloorUnion.cover _ (fun j i => i=n+j)
    · intro i h r
      have := l i r
      have := tight h size p r
      exact ⟨i-n,by omega,by omega⟩
    · intros;omega
  · have r (i : Nat) : ¬ Pay a d (key d (2^d+i)) := fun h => g ⟨i,h⟩
    simp only [bit,if_neg (r _),Competition.empty,Nat.zero_le]

noncomputable def rest (A : Nat → Cell) (m d : Nat) (f : Key → Nat) (v : Key) :=
  if ∃ j<m, Pay (A j) d v then 0 else f v

theorem ledger (A : Nat → Cell) (W : Nat → Nat) (m d : Nat) (f : Key → Nat)
    (bound : ∀ v, f v ≤ 1)
    (size : ∀ j<m, (A j).q*(2*2^d)<(3*(A j).B+4)*W j) :
    count d (2^d) f ≤ count d (2^d) (rest A m d f) + bill W m := by
  induction m with
  | zero => simp [rest,bill,count]
  | succ m ih =>
    have u := ih (fun j l => size j (by omega))
    have r : count d (2^d) (rest A m d f) ≤
        count d (2^d) (rest A (m+1) d f) +
          bill (fun i => bit (Pay (A m) d (key d (2^d+i)))) (2^d) := by
      unfold count
      rw [← TripleAverage.add]
      apply HubVariance.mono
      intro i _
      generalize key d (2^d+i)=v
      have := bound v
      unfold rest bit
      split
      · omega
      next h =>
        split
        next g =>
          obtain ⟨j,l,p⟩ := g
          have e : j=m := by
            by_cases b : j<m
            · exact False.elim (h ⟨j,b,p⟩)
            · omega
          subst j
          rw [if_pos p];omega
        · omega
    have := one (A m) d (W m) (size m (by omega))
    rw [bill]
    omega

theorem residual (A : Nat → Cell) (W : Nat → Nat) (m d c : Nat) (f : Key → Nat)
    (bound : ∀ v, f v ≤ 1)
    (size : ∀ j<m, (A j).q*(2*2^d)<(3*(A j).B+4)*W j)
    (small : 2*c*bill W m ≤ 2^d) (h : 2^d ≤ c*count d (2^d) f) :
    3^d ≤ (51*(2*c))^3 * weight d (2^d) (rest A m d f) := by
  have a := Nat.mul_le_mul_left (2*c) (ledger A W m d f bound size)
  rw [Nat.mul_add, Nat.mul_assoc 2 c (count d (2^d) f)] at a
  have b : 2^d ≤ 2*c*count d (2^d) (rest A m d f) := by omega
  have u := uniform d (2^d) (51*(2*c)) (rest A m d f)
    (fun k => by unfold rest; split; · omega
                 exact bound k)
  have r := Nat.mul_le_mul_left (51*3^d) b
  rw [← Nat.mul_assoc,Nat.mul_right_comm 51 (3^d) (2*c)] at r
  have t := Nat.le_of_mul_le_mul_right (Nat.le_trans r u)
    (Nat.pow_pos (by decide : 0<2))
  omega

theorem flowResidual (A : Nat → Cell) (W : Nat → Nat) (m d c J : Nat)
    (w : Nat → Nat → Nat) (p : 9*steps c ≤ d) (g : Flow w J)
    (low : 2*2^d ≤ 3^J) (high : 3^J ≤ 6*2^d)
    (size : ∀ j<m, (A j).q*(2*2^d)<(3*(A j).B+4)*W j)
    (small : 2*(8*c)*bill W m ≤ 2^d) (h : 2^d ≤ c*sum live (2^d) (2^d)) :
    3^d ≤ (51*(2*(8*c)))^3 * weight d (2^d) (rest A m d (selected w c d J)) := by
  apply residual A W m d (8*c) _ _ size small (retain w J c d p g low high h)
  intro v
  unfold selected
  split
  · exact centerBound _ _ _
  · omega
#print axioms flowResidual
end MobileLedger

namespace MobileLedger
open CrossScale Clock24 ChargeLanding FloorVisits OddCharge LandingTile
open Classical

-- The octave containing the corrected input is one of two adjacent ones.
theorem octaves {x t z B q N : Nat} (h : Landing B x z t)
    (k : odds x t=q) (lo : N≤x) (hi : x<2*N) (cap : 2*q≤3*B+4) :
    hit (3^q*N) z t ∨ hit (2*(3^q*N)) z t := by
  have u := ChargeLanding.early x t B (fun j a _ => h.2.2 j a)
  have a := ForkCollision.lossEq x t
  have e : 2*loss x t ≤ top x t := by
    have w := Nat.mul_le_mul_right (top x t) cap
    rw [← k, Nat.mul_assoc 2 (odds x t)] at w
    apply Nat.le_of_mul_le_mul_left _ (show 0<3*B+4 by omega)
    rw [Nat.mul_left_comm]
    omega
  unfold top at e a
  rw [h.1] at e a
  rw [k] at a
  have p := Nat.mul_le_mul_left (3^q) lo
  have r := Nat.mul_lt_mul_of_pos_left hi (Nat.pow_pos (by decide : 0<3) (n:=q))
  rw [Nat.mul_left_comm (3^q) 2] at r
  unfold hit
  omega

theorem tileUnique {A z i j : Nat} (p : hit A z i) (r : hit A z j) : i=j := by
  have aux (a b : Nat) (x : hit A z a) (y : hit A z b) : b≤a := by
    apply Nat.le_of_not_gt
    intro l
    have h := Nat.mul_le_mul_right z (Nat.pow_le_pow_right (by decide : 0<2)
      (show a+1≤b by omega))
    rw [Nat.pow_succ,Nat.mul_comm _ 2,Nat.mul_assoc] at h
    unfold hit at x y
    omega
  exact Nat.le_antisymm (aux _ _ r p) (aux _ _ p r)

noncomputable def clock (A z : Nat) :=
  if h : ∃ j, hit A z j then Classical.choose h else 0

theorem canonical {A z j : Nat} (p : hit A z j) : clock A z=j := by
  have e : ∃ i, hit A z i := ⟨j,p⟩
  unfold clock
  rw [dif_pos e]
  exact tileUnique (Classical.choose_spec e) p

def label (B z q d : Nat) (v : WordClasses.Key) :=
  ∃ t, Pay ⟨B,z,t,q⟩ d v

noncomputable def cellAt (B z q d a : Nat) : Cell :=
  ⟨B,z,clock (a*(3^q*2^d)) z-d,q⟩

theorem two {B z q d x : Nat} (lo : 2^d≤x) (hi : x<2*2^d)
    (cap : 2*q≤3*B+4) (p : label B z q d (WordClasses.key d x)) :
    Pay (cellAt B z q d 1) d (WordClasses.key d x) ∨
    Pay (cellAt B z q d 2) d (WordClasses.key d x) := by
  obtain ⟨t,h⟩ := p
  obtain ⟨r,k⟩ := lift lo h
  rcases octaves r k lo hi cap with a|a
  · left
    unfold cellAt
    simp only [Nat.one_mul,canonical a,Nat.add_sub_cancel_left]
    exact h
  · right
    unfold cellAt
    simp only [canonical a,Nat.add_sub_cancel_left]
    exact h
end MobileLedger

namespace MobileLedger
open CrossScale Clock24 ChargeLanding FloorVisits OddCharge LandingTile
open FloorBand FloorTernary WordClasses CentralSupport FoldShell WordCover
open Classical

noncomputable def both (B z q : Nat → Nat) (m d : Nat) (f : Key → Nat) :=
  rest (fun j => cellAt (B j) (z j) (q j) d 2) m d
    (rest (fun j => cellAt (B j) (z j) (q j) d 1) m d f)

theorem miss {B z q : Nat → Nat} {m d x : Nat} {f : Key → Nat}
    (lo : 2^d≤x) (hi : x<2*2^d)
    (cap : ∀ j<m, 2*q j≤3*B j+4)
    (p : both B z q m d f (key d x) ≠ 0) :
    ∀ j<m, ¬label (B j) (z j) (q j) d (key d x) := by
  intro j l r
  have a := two lo hi (cap j l) r
  unfold both rest at p
  split at p
  · omega
  next u =>
    split at p
    · omega
    next v =>
      rcases a with b|b
      · exact v ⟨j,l,b⟩
      · exact u ⟨j,l,b⟩

theorem sweep (B z q W : Nat → Nat) (m d c : Nat) (f : Key → Nat)
    (bound : ∀ v, f v ≤ 1)
    (size : ∀ j<m, q j*(2*2^d)<(3*B j+4)*W j)
    (small : 4*c*bill W m ≤ 2^d) (h : 2^d ≤ c*count d (2^d) f) :
    3^d ≤ (51*(2*c))^3 * weight d (2^d) (both B z q m d f) := by
  let A := fun a j => cellAt (B j) (z j) (q j) d a
  have b (a m : Nat) (g : Key → Nat) (l : ∀ v, g v ≤ 1) (v : Key) :
      rest (A a) m d g v ≤ 1 := by
    unfold rest;split
    · omega
    · exact l v
  have u := ledger (A 1) W m d f bound size
  have v := ledger (A 2) W m d _ (b 1 m f bound) size
  have h1 := Nat.mul_le_mul_left (2*c) u
  have h2 := Nat.mul_le_mul_left (2*c) v
  rw [Nat.mul_add, Nat.mul_assoc 2 c (count d (2^d) f)] at h1
  rw [Nat.mul_add] at h2
  rw [Nat.mul_assoc 4] at small
  rw [Nat.mul_assoc 2 c (bill W m)] at h1 h2
  have r : 2^d ≤ 2*c*count d (2^d) (rest (A 2) m d (rest (A 1) m d f)) := by omega
  have t := uniform d (2^d) (51*(2*c)) _ (b 2 m _ (b 1 m f bound))
  have s := Nat.mul_le_mul_left (51*3^d) r
  rw [← Nat.mul_assoc,Nat.mul_right_comm 51 (3^d) (2*c)] at s
  have e := Nat.le_of_mul_le_mul_right (Nat.le_trans s t)
    (Nat.pow_pos (by decide : 0<2))
  unfold both
  dsimp [A] at e
  omega

theorem rootSweep (B z q W : Nat → Nat) (m d c J a : Nat)
    (w : Nat → Nat → Nat) (p : 9*steps c ≤ d) (g : Flow w J)
    (low : 2*2^d ≤ 3^J) (high : 3^J ≤ 6*2^d)
    (big : ∀ s, cost d s≤2*c*d → a<2^s)
    (size : ∀ j<m, q j*(2*2^d)<(3*B j+4)*W j)
    (small : 4*(8*c)*bill W m ≤ 2^d)
    (h : 2^d ≤ c * sum (FloorRoot.indicator a) (2^d) (2^d)) :
    3^d ≤ (51*(2*(8*c)))^3 * weight d (2^d)
      (both B z q m d (FloorRoot.single a w c d J)) := by
  apply sweep B z q W m d (8*c) _ _ size small (FloorRoot.retain a w J c d p g low high big h)
  intro v
  unfold FloorRoot.single
  split
  · exact FloorRoot.atBound _ _ _ _
  · omega

#print axioms two
#print axioms miss
#print axioms rootSweep
end MobileLedger
