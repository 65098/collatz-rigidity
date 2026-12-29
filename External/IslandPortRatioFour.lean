-- Lean 4.30.0-rc2. Early shared state forces separation below a right high-word tile.
import IslandPortRatioReplica
import IslandPortRatioLimit
namespace IslandPortRatioFour
open GuardPackShape GuardDualTable ForestGateFamily ForestGateUniversal IslandPortRatioRect
open Classical CrossScale Clock24 IslandRestart IslandLadder OddCharge StripGateDual
open StripGateBridge GuardLinkRect StripGatePixel
noncomputable section
def cut (n : ℕ) := 4*GuardPackShape.base n
def gain (n : ℕ) := GuardPackShape.base n/100

theorem scales {n h k : ℕ} (a : 5000≤n) (s : InBlock h n) (u : InBlock k n) :
    let d := 1800*(h/2048)
    cut n < 2^(IslandPortDigitAfter.clock h) ∧
    IslandPortDigitAfter.clock h+d+gain n≤stop n k ∧
    500*cut n+2400*1800<2310*d ∧ d+height n≤h := by
  have t := Nat.pow_le_pow_left (show 1000*(n+2)≤1001*(n+1) by omega) 6
  rw [mul_pow,mul_pow] at t
  obtain ⟨s1,s2⟩ := s
  have b := Nat.pow_le_pow_left (show 5000≤n+1 by omega) 6
  have c := IslandPortDigitAfter.wide (show 1000000≤h by omega)
  have p := u.1
  have m := Nat.lt_log2_self (n:=7*h)
  unfold cut gain GuardPackShape.base stop precision height
  unfold IslandPortDigitAfter.clock at *
  dsimp
  omega

theorem beforeCut {n h k x : ℕ} (a : 5000≤n) (s : InBlock h n) (u : InBlock k n)
    (p : x∈both h) :
    ∀ i≤cut n, ¬Hit (1800*(h/2048)) x i := by
  have g := (Finset.mem_filter.mp (Finset.mem_filter.mp p).1).2
  unfold IslandLadderMass.exceptional at g
  obtain ⟨t,m,_,b⟩ := ladder g 1800 (by omega)
  have := (scales a s u).2.2.1
  exact fun _ l => m.2 _ (by omega)

theorem spread {n h k x y t : ℕ} (a : 5000≤n) (s : InBlock h n) (u : InBlock k n)
    (p : x∈both h) (v : t≤cut n) (e : run x t=run y t) (o : odds x t=odds y t) :
    y<x+2^(stop n k-gain n) := by
  obtain ⟨c,r,_⟩ := scales a s u
  have f := IslandRestart.box (x:=x) (t:=t) (d:=1800*(h/2048))
    (fun i l => beforeCut a s u p i (l.le.trans v))
  unfold OddCharge.top at f
  rw [e,o] at f
  have z := Nat.le_of_mul_le_mul_left ((ordered y t).trans f) (by positivity : 0<3^odds y t)
  apply z.trans_lt
  apply Nat.add_lt_add_left
  apply (Nat.mul_lt_mul_of_pos_right (v.trans_lt c) (Nat.two_pow_pos _)).trans_le
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem clock {n : ℕ} {D : Data n} (a : 5000≤n) (d : Ok D) (j : Fin (n+1)) :
    cut n < D.m j := by
  obtain ⟨s,g,f,_⟩ := d.2 j
  by_contra! l
  apply beforeCut a s s g _ l
  have x := (Finset.mem_filter.mp (edgeOf (Finset.mem_filter.mp g).1)).2.1
  have w := (Nat.mul_le_mul_left (3^odds (X D j) (D.m j)) x).trans
    ((ordered _ _).trans (Nat.mul_le_mul_left _ (f.1.trans_le f.2.1)))
  apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos (height n))
  rw [mul_assoc,← pow_add]
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (scales a s s).2.2.2)).trans w

theorem suffix {x y m u : ℕ} (l : u≤m) (e : run x m=run y m) (o : odds x m=odds y m)
    (a : run x u%2^(m-u)=run y u%2^(m-u)) : run x u=run y u ∧ odds x u=odds y u := by
  have h (z : ℕ) : run z m=run (run z u%2^(m-u)) (m-u)+
      3^odds (run z u%2^(m-u)) (m-u)*(run z u/2^(m-u)) := by
    have s := (DeepFork.shadow (run z u%2^(m-u)) (run z u/2^(m-u)) (m-u)).2
    rwa [Nat.mod_add_div,← shifted,Nat.add_sub_of_le l] at s
  rw [h x,h y,a] at e
  have v := Nat.eq_of_mul_eq_mul_left (by positivity : 0<3^odds (run y u%2^(m-u)) (m-u))
    (Nat.add_left_cancel e)
  have k : run x u=run y u := by
    exact (Nat.mod_add_div _ (2^(m-u))).symm.trans
      ((congrArg₂ Nat.add a (congrArg (2^(m-u)*·) v)).trans (Nat.mod_add_div _ _))
  have b := ChargeLanding.splitOdds x u (m-u)
  have c := ChargeLanding.splitOdds y u (m-u)
  rw [Nat.add_sub_of_le l,k] at b
  rw [Nat.add_sub_of_le l] at c
  exact ⟨k,by omega⟩

def word {n : ℕ} (D : Data n) (j : Fin (n+1)) (u : ℕ) :=
  run (X D j) u%2^(D.m j-u)
open StripTriGraph StripTriStamp StripBucketJoint
variable {n : ℕ} {D E : Data n} {j J k K : Fin (n+1)}
theorem close (a : 5000≤n) (d : Ok D) (g : Ok E)
    (h : D.h j=E.h J) (f : tag D j=tag E J) (z : D.z j=E.z J)
    {u : ℕ} (b : u≤cut n) (p : word D j u=word E J u)
    (k : Fin (n+1)) :
    X E J<X D j+2^(stop n (D.h k)-gain n) := by
  have m : D.m j=E.m J := congrArg (fun s : Tag => s.1.1.1) f
  have o : GuardDualTable.o D j=GuardDualTable.o E J := congrArg (fun s : Tag => s.1.1.2) f
  have r := (d.2 j).2.2.1.1
  have t := (g.2 J).2.2.1.1
  unfold word at p
  unfold GuardDualTable.o at o
  rw [← m] at o p t
  obtain ⟨i,l⟩ := suffix (b.trans (clock a d j).le) (r.trans (z.trans t.symm)) o p
  exact spread a (d.2 j).1 (d.2 k).1 (d.2 j).2.1 b i l

theorem right (a : 5000≤n) (d : Ok D) (g : Ok E)
    (b : D.h k<D.h j) (f : E.h K<E.h J)
    (e : D.h k=E.h K) (m : tag D k=tag E K)
    (p : X D j/2^stop n (D.h k)=X E J/2^stop n (D.h k)) :
    D.v k=E.v K := by
  apply (determine a d g e m ?_).2
  have w (x h z I : ℕ) (l : I≤h+1) (t : h<z) :
      prefixAt x h/2^I=(prefixAt x z/2^I)%2^(h+1-I) := by
    have y : prefixAt x h=prefixAt x z%2^(h+1) :=
      (Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (Nat.succ_le_succ t.le))).symm
    rw [y,show 2^(h+1)=2^I*2^(h+1-I) by rw [← pow_add,Nat.add_sub_of_le l],
      Nat.mod_mul,Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),Nat.div_eq_of_lt
        (Nat.mod_lt _ (Nat.two_pow_pos _)),zero_add]
  unfold hi digit X
  rw [← e,w D.y _ (D.h j) _ (Nat.sub_le _ _) b,w E.y _ (E.h J) _ (Nat.sub_le _ _) (e.trans_lt f)]
  unfold X stop at p
  rw [p]
#print axioms clock
#print axioms close
#print axioms right
end
end IslandPortRatioFour
