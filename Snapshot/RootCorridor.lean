-- Lean 4.19 and 4.30.0-rc2. Uses neither injectivity nor a density assumption.
import RootLedger
namespace RootCorridor
open FloorRoot CrossScale Clock24 GateTest WordCover FloorVisits RootLedger
open Classical

-- Every incoming odd predecessor of any future point has to clear this floor.
def Corridor (a b : Nat) :=
  (∀ t, a ≤ run b t) ∧
  (∀ t y i, y%3≠0 → run y i=run b t → a≤y) ∧
  (∀ t y i, y%2=1 → run y i=run b t → 2*a≤3*y+1) ∧
  (∀ t k r m, 2^r*run b t+1=3^k*m → 2*a+2≤3*(2^k*m)) ∧
  (∀ t k r m, 2^r*run b t+1=3^k*m → (2^k*m)%3≠1 → a+1≤2^k*m)

theorem oddsFloor {a b : Nat} (p : Minimum a) (f : ¬Converges b)
    (t y i : Nat) (e : run y i=run b t) :
    (y%3≠0 → a≤y) ∧ (y%2=1 → 2*a≤3*y+1) := by
  have g : ¬Converges y := fun c => f ((reach b t).mpr (e ▸ (reach y i).mp c))
  constructor
  · intro u;exact p.2.2.2 _ (by omega) u g
  · intro o
    have step : T y=(3*y+1)/2 := by simp [T,o]
    have h : ¬Converges (T y) := fun z => g (CollatzResearch.fromStep y z)
    have l := p.2.2.2 (T y) (by omega) (by omega) h
    omega

theorem twoPower (r z : Nat) : run (2^r*z) r=z := by
  induction r with
  | zero => simp [run]
  | succ r ih =>
    rw [Nat.pow_succ,Nat.mul_right_comm,Nat.mul_comm _ 2,Nat.add_comm r,shifted]
    have h (v : Nat) : run (2*v) 1=v := by simp [run,T]
    rw [h,ih]

theorem corridor {a b : Nat} (p : Minimum a) (hit : Hits a b) (u : b%3≠0) :
    Corridor a b := by
  obtain ⟨f,l⟩ := outside p hit u
  have h (t k r m : Nat) (e : 2^r*run b t+1=3^k*m) :
      2*a+2≤3*(2^k*m) ∧ ((2^k*m)%3≠1 → a+1≤2^k*m) := by
    by_cases q : k=0
    · subst k
      have := Nat.le_mul_of_pos_left (run b t) (Nat.pow_pos (by decide : 0<2) : 0<2^r)
      have := l t
      simp only [Nat.pow_zero,Nat.one_mul] at e ⊢
      omega
    have mp : 0<m := by by_cases r : m=0; · rw [r,Nat.mul_zero] at e;omega
                        omega
    have j : 0<2^k*m := Nat.mul_pos (Nat.pow_pos (by decide)) mp
    let y := 2^k*m-1
    have d : run y k=2^r*run b t := by
      have w := DepthBarrier.climb k y m (by unfold y;omega)
      omega
    have o : y%2=1 := by
      cases k with
      | zero => omega
      | succ k =>
        unfold y
        rw [Nat.pow_succ,Nat.mul_right_comm]
        rw [Nat.pow_succ,Nat.mul_right_comm] at j
        omega
    have v : run y (k+r)=run b t := by rw [shifted,d,twoPower]
    obtain ⟨c,g⟩ := oddsFloor p f t y _ v
    have := g o
    unfold y at *
    omega
  exact ⟨l,fun t y i c e => (oddsFloor p f t y i e).1 c,
    fun t y i o e => (oddsFloor p f t y i e).2 o,
    fun t k r m e => (h t k r m e).1,fun t k r m e => (h t k r m e).2⟩

theorem entrance {a b : Nat} (p : Minimum a) (hit : Hits a b) (u : b%3≠0)
    (g : a<b) : ∃ j, Landing a b a (j+1) ∧ run b j=2*a ∧ Corridor a b := by
  have h := corridor p hit u
  obtain ⟨i,e,m⟩ := FloorUnion.least hit
  cases i with
  | zero => rw [run] at e;omega
  | succ j =>
    refine ⟨j,⟨e,Nat.le_refl _,?_⟩,?_,h⟩
    · intro l q
      have := h.1 l
      by_cases v : run b l=a
      · have := m l v;omega
      · omega
    · have := h.1 j
      rw [run] at e
      unfold T at e;split at e <;> omega

#print axioms corridor
#print axioms entrance
end RootCorridor

namespace RootCorridor
open RootLedger FloorRoot FloorVisits Clock24 CrossScale OddCharge CentralSupport WordClasses WordCover
open Classical
def Restricted (a c d J : Nat) (l : List FlowCover.Cell) (B z q : Nat → Nat)
    (m : Nat) (v : Key) :=
  Survivor a c d J l B z q m v ∧
  (∃ j, Landing a v.1 a (j+1) ∧ run v.1 j=2*a ∧ Corridor a v.1) ∧
  ∀ i, ¬GateTest.Converges (run v.1 i)

theorem necessary (a c d J m : Nat) (l : List FlowCover.Cell) (B z q W : Nat → Nat)
    (pa : Minimum a) (p : 9*FloorBand.steps c≤d) (low : 2*2^d≤3^J) (high : 3^J≤6*2^d)
    (big : ∀ s, cost d s≤2*c*d → a<2^s)
    (ne : l≠[]) (cheap : 48*c*FlowCover.tree J l 0 0 < 3^J)
    (cl : ∀ j<m, 2*q j≤3*B j+4)
    (size : ∀ j<m, q j*(2*2^d)<(3*B j+4)*W j)
    (small : 4*(8*c)*bill W m ≤ 2^d)
    (h : 2^d ≤ c * FoldShell.sum (indicator a) (2^d) (2^d)) :
    3^d ≤ (51*(2*(8*c)))^3 * CentralSupport.weight d (2^d)
      (fun v => bit (Restricted a c d J l B z q m v)) := by
  have g := pa.1
  apply Nat.le_trans (lower a c d J m l B z q W (by omega) p low high big ne cheap cl size small h)
  apply Nat.mul_le_mul_left
  unfold CentralSupport.weight
  generalize keys d (2^d) (2^d) = ks
  induction ks with
  | nil => exact Nat.le_refl _
  | cons v ks ih =>
    rw [total,total]
    apply Nat.add_le_add _ ih
    apply Nat.mul_le_mul_right
    by_cases s : Survivor a c d J l B z q m v
    · have f := s.2.2.2.2.2 pa
      have t := big _ s.2.1
      obtain ⟨i,_,_,_,e⟩ := s.1
      have u : v.1%3≠0 := by
        have gt : 0<v.2 := by
          by_cases o : v.2=0
          · rw [o,Nat.pow_zero] at t;omega
          · omega
        rw [← e] at gt ⊢
        exact unitAfter gt
      have r : a<v.1 := by
        apply Nat.lt_of_lt_of_le t
        rw [← e]
        exact FloorVisits.early (Nat.le_add_right _ _) (Nat.le_refl d)
      have b : Restricted a c d J l B z q m v :=
        ⟨s,entrance pa s.2.2.1 u r,fun i e => f.1 ((reach _ i).mpr e)⟩
      simp [bit,b,s]
    · simp [bit,s]
#print axioms necessary
end RootCorridor
