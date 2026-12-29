-- Lean 4.30.0-rc2. A necessary exponential approximation for any double hit.
import GuardLinkTopSquare
namespace GuardLinkTopResonance
open ForestGateFamily GuardDualTable GuardDualFuture StripPoolAfter StripNearTest
open FloorVisits CrossScale Clock24 StripPreSpan Finset StripPoolVisit GuardLinkTopWindow GuardLinkTopPair
open GuardLinkTopZoom GuardLinkTopCells GuardLinkTopCount
variable {n x y z v t u l m : ℕ} {U : Finset ℕ}
def precQ (n : ℕ) := 2^(height n/2-3)
def Resonant (n : ℕ) := ∃ i j : ℕ, 0 < i ∧ j≤M n ∧ i≤2*j+1 ∧
    (precQ n+1)*2^i>precQ n*3^j ∧ (precQ n+1)*3^j>precQ n*2^i

theorem precision (a : 2^128≤n) :
    precQ n*(diameter n+margin n)≤2^(height n-1) := by
  have r := GuardLinkFlowAvoid.high a
  have h : margin n<2^(height n/2) :=
    (room a).trans_le (Nat.pow_le_pow_right (by decide) (by unfold g;omega))
  have v : diameter n+margin n≤2^(height n/2+1) := by unfold diameter;rw [pow_succ];omega
  apply (Nat.mul_le_mul_left _ v).trans
  unfold precQ
  rw [←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem necessary (a : 2^128≤n) (Z : z∈shell n) (V : v∈shell n)
    (L : Landing (2^height n) x z t) (R : Landing (2^height n) y v u)
    (b : t≤M n) (d : u≤M n)
    (h : Close (GuardLinkTopWindow.K n) (2^l*x) (2^m*y))
    (w : v≤z+diameter n) (w' : z≤v+diameter n) (s : t+l<u+m) : Resonant n := by
  have h' : Close (GuardLinkTopWindow.K n) (2^m*y) (2^l*x) := ⟨h.2,h.1⟩
  have o := timeOrder a V R L d h' s.le
  let i := u+m-(t+l)
  let j := odds y u-odds x t
  have T : 2^(u+m)=2^i*2^(t+l) := by unfold i;rw [←pow_add,Nat.sub_add_cancel s.le]
  have O : 3^odds y u=3^j*3^odds x t := by unfold j;rw [←pow_add,Nat.sub_add_cancel o]
  have p : 0<precQ n := Nat.two_pow_pos _
  have A : (precQ n+1)*2^i>precQ n*3^j := by
    by_contra! e
    apply (precision a).not_gt
    apply separate a Z L R b h p w
    rw [T,O]
    linarith only [Nat.mul_le_mul_left (3^odds x t*2^(t+l)) e]
  have B : (precQ n+1)*3^j>precQ n*2^i := by
    by_contra! e
    apply (precision a).not_gt
    apply separate a V R L d h' p w'
    rw [T,O]
    linarith only [Nat.mul_le_mul_left (3^odds x t*2^(t+l)) e]
  refine ⟨i,j,by unfold i;omega, (Nat.sub_le _ _).trans ((ForestGateFiber.oddCount _ _).trans d),?_,A,B⟩
  have g : 3^j≤2^(2*j) := by rw [pow_mul];exact Nat.pow_le_pow_left (by decide) _
  apply (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
  apply Nat.le_of_mul_le_mul_left _ p
  rw [pow_succ]
  linarith only [B,Nat.mul_le_mul (show precQ n+1≤2*precQ n by omega) g]

theorem pair (a : 2^128≤n) (Z : z∈shell n) (V : v∈shell n) (s : Strong n z v)
    (h : wide n U) {lo : ℕ} (b : HitsBox n U lo z) (c : HitsBox n U lo v) : Resonant n := by
  obtain ⟨q,r,x,t,l,L,A,G⟩ := b
  obtain ⟨f,g,y,u,m,R,B,H⟩ := c
  rcases lt_trichotomy (t+l) (u+m) with e|e|e
  · exact necessary a Z V L R A B (h _ G _ H) (by omega) (by omega) e
  · exact False.elim (noTime a s Z V L R A B (h _ G _ H) e)
  exact necessary a V Z R L B A (h _ H _ G) (by omega) (by omega) e
open StripPoolFour
open ForestGateFamily ForestPoolPairs ForestHiddenPrefix StripPoolSample StripPoolBlind
open ForestJointSafe IslandPortRatioPalette IslandPortRatioRelay StripNearTest StripPoolAfter
open GuardDualSlope IslandPortRatioPoolWord Finset Classical GuardLinkJumpExtreme
open StripPoolPolicy IslandPortRatioFineJoint IslandPortRatioFinePack StripPoolOnline
open IslandPortRatioOrdered StripPoolVisit StripPoolDynamic GuardDualTable Filter GateTest
noncomputable section
variable {f : ℕ → Sample n} {W E I Y : Finset ℕ} {r : ℕ → ℕ → ℕ}
def Single (f : ℕ → Sample n) (E W : Finset ℕ) (r : ℕ → ℕ → ℕ) :=
  ∀ m∈E,∀ U : Finset ℕ, wide n U → ∀ lo, ∀ I⊆range (m+1),∀ Y⊆W,
  (∀ i∈I,∃ z∈lot (f i),HitsBox n U lo z) →
  (∀ x∈Y,∃ i∈E,∃ j b,HitsBox n U lo (out (atRow (F f i) (r x i)) j b)) →
  I.card + Y.card ≤ 1
theorem one (off : ¬Resonant n) (a0 : 2^128≤n) (o : Ordered (count n) (fun _ => True) f)
    (s : E⊆range (count n)) (p : ∀ i∈E, real (F f i))
    (c : Complex f E W 0) (g : ∀ x∈W,RowsAt f x E (r x)) (l : Guarded f E W r) :
    Single f E W r := by
  intro m M U h lo I sub Y y H G
  choose! z Z b using H
  choose! i u j d t using G
  have q (w) (w0 : w∈I) : w≤m := Nat.le_of_lt_succ (mem_range.mp (sub w0))
  have q0 (w) (w0 : w∈I) : w<count n := (q w w0).trans_lt (mem_range.mp (s M))
  let v := fun x => out (atRow (F f m) (r x m)) (j x) (d x)
  have ve (x) (X : x∈Y) : HitsBox n U lo (v x) := by
    unfold v
    rw [(g x (y X)).2 m M (i x) (u x X) (j x) (d x)]
    exact t x X
  have z0 (w) (w0 : w∈I) := StripPoolSample.inside a0 (o.1 _ (q0 w w0)).1 (Z w w0)
  have v0 (x) (X : x∈Y) := StripPoolFour.inside a0 (info (p m M) ((g x (y X)).1 m M).1 (j x)).1 (j x) (d x)
  let A := fun (_ : ℕ) => (0 : Fin 1)
  let B := fun (_ : ℕ) => (0 : Fin 1)
  have ai : Set.InjOn A ↑I := by
    intro w a1 k a2 e
    by_contra ne
    apply off
    exact pair a0 (z0 w a1) (z0 k a2)
      (rich o w (q0 w a1) k (q0 k a2) ne _ (Z w a1) _ (Z k a2)) h (b w a1) (b k a2)
  have bi : Set.InjOn B ↑Y := by
    intro x X w R e
    by_contra ne
    have r0 := (g x (y X)).1 m M
    have r1 := (g w (y R)).1 m M
    apply off
    exact pair a0 (v0 x X) (v0 w R)
      ((c x (y X) w (y R) ne m M m M _ r0.1 _ r1.1 r0.2.1 r1.2.1 _ _).1 _ _)
      h (ve x X) (ve w R)
  have ab : Disjoint (I.image A) (Y.image B) := by
    apply disjoint_left.mpr
    intro w X V
    obtain ⟨k,K,rfl⟩ := mem_image.mp X
    obtain ⟨x,R,e⟩ := mem_image.mp V
    apply off
    exact pair a0 (z0 k K) (v0 x R)
      (l x (y R) m M (j x) (d x) k (q k K) _ (Z k K)) h (b k K) (ve x R)
  rw [←card_image_of_injOn ai,←card_image_of_injOn bi,←card_union_of_disjoint ab]
  exact (card_le_univ _).trans (by simp)
#print axioms pair
#print axioms one
end
end GuardLinkTopResonance
