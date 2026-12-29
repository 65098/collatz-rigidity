-- Lean 4.19 / 4.30-rc2. DoorClock. D may be Nat.log2 z.
import DoorClock
namespace DoorWindow
open CrossScale Clock24 GateTest FloorRoot GuardSwitch DoorClock LastOdd
def width (D t m : Nat) := if m≤D then D else D-(t-m)

theorem bound {z t m D x s : Nat} (p : Period z t) (l : m<t) (g : Check z D)
    (v : 0<width D t m) (u : x%3≠0) (q : s≤width D t m)
    (e : run x s=run z m) : z≤x := by
  apply Nat.le_of_not_gt
  intro r
  unfold width at *
  split at q
  · exact g x r u s q m (by omega) e
  · exact g x r u (s+(t-m)) (by split at v <;> omega) 0 (by omega)
      (by rw [shifted,e,← shifted,Nat.add_sub_of_le (by omega),p.2.1,run])

theorem barrier {z t m D b n : Nat} (p : Period z t) (l : m<t) (g : Check z D)
    (low : ∀ j,z≤run z j) (pos : 0<n) (f : BasinDoor.First z b n) (ub : b%3≠0) (gap : b<z)
    (e : run b n=run z m) :
    let w := width D t m
    w<n ∧ (∀ i<n, n≤i+w → z<run b i) ∧
      2^(n-w)*(z+1)≤3^(n-w)*(b+1) := by
  let w := width D t m
  have n0 := pos
  have high : ∀ i<n, n≤i+w → z<run b i := by
    intro i r s
    have v := bound p l g (show 0<w by omega) (GateTest.unit b i ub)
      (show n-i≤w by omega) (by rw [← shifted,Nat.add_sub_of_le (by omega),e])
    exact Nat.lt_of_le_of_ne v (fun h => f.2 i r ⟨0,h⟩)
  have h : w<n := by
    apply Nat.lt_of_not_ge
    intro y
    have u : z<b := high 0 n0 (by omega)
    omega
  have a : z≤run b (n-w) := by
    by_cases v : 0<w
    · exact Nat.le_of_lt (high _ (by omega) (by omega))
    rw [show w=0 by omega,Nat.sub_zero,e]
    exact low m
  exact ⟨h,high,Nat.le_trans (Nat.mul_le_mul_left _ (by omega : z+1≤run b (n-w)+1))
    (RiseExact.ceiling b (n-w))⟩

theorem lowDoor {z t m D W : Nat} (p : Period z t) (l : m<t) (g : Check z D)
    (pos : 0<D) (e : W=run z m) (r : W%9=2 ∨ W%9=8) (small : 2*W<3*z+1) :
    D<m ∧ D<t-m+1 ∧ 2*D<t := by
  obtain ⟨x,q⟩ := (valid W 0).mpr (by simpa using r)
  have k := q.2.2
  rw [Nat.pow_zero,Nat.one_mul] at k
  have b : width D t m<1 := by
    apply Nat.lt_of_not_ge
    intro v
    have := bound p l g v q.2.1 v ((hit q).trans e)
    omega
  unfold width at b
  split at b <;> omega

-- All possible competitors along this particular tail, not just b.
theorem tailTest {z t m D b n : Nat} (p : Period z t) (l : m<t)
    (f : BasinDoor.First z b n) (e : run b n=run z m) (i : Nat) (v : i≤n) :
    (∃ r≤D, ∃ j≤D, run (run b i) r=run z j) ↔ deadline (n-i) m t≤D := by
  have a : BasinDoor.First z (run b i) (n-i) := by
    refine ⟨by rw [← shifted,Nat.add_sub_of_le v];exact f.1,?_⟩
    intro j h
    rw [← shifted];exact f.2 _ (by omega)
  exact sharp p ⟨0,rfl⟩ a l (by rw [← shifted,Nat.add_sub_of_le v,e]) _

#print axioms barrier
#print axioms lowDoor
#print axioms tailTest
end DoorWindow
