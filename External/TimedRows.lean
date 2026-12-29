import TimedShift
namespace TimedRows
open Finset Classical TimedShift TimedMean TimedClock
noncomputable section
variable {D B R N J i u v : ℕ}

structure Room (D B R N : ℕ) : Prop where
  odd : D%2=1
  warm : ∃ a, FuseTime.Ready a ∧ FuseWarm.K a+51 ≤ R
  pos : 0<R
  big : 0<B
  width : D ≤ 2^(R*R)
  length : 32*2^(steps B R) ≤ N

def cell (J D N i v : ℕ) := bit J (N*D+i*D+v)
def col (J D N v : ℕ) := ∑ i ∈ range N, cell J D N i v
def row (J D N i : ℕ) := ∑ v ∈ range D, cell J D N i v
def changes (J D N u v : ℕ) :=
  ∑ i ∈ range N, if cell J D N i u = cell J D N i v then 0 else 1

theorem common (a : Room D B R N) (h : u ≤ v) (l : v<D) (J : ℕ) :
    B*changes J D N u v ≤ 514*N := by
  obtain ⟨t,g,k⟩ := a.warm
  have x := a.length
  have y : N≤N*D := Nat.le_mul_of_pos_right _ (by omega)
  have w : v-u ≤ 2^(R*R) := (Nat.sub_le ..).trans (l.le.trans a.width)
  apply le_trans _ (cost a.odd g a.pos k a.big w (by omega : 2^(steps B R)≤N) (N*D+u))
  apply Nat.mul_le_mul_left
  apply sum_le_sum
  intro j _
  have e : N*D+u+D*j = N*D+j*D+u := by ring
  have f : N*D+u+D*j+(v-u) = N*D+j*D+v := by rw [e];omega
  unfold different cell bit
  rw [f,e]
  by_cases r : CrossScale.run (N*D+j*D+u) (steps B R) = CrossScale.run (N*D+j*D+v) (steps B R)
  · have b : GridVisit.visits 32 J (N*D+j*D+u) ↔ GridVisit.visits 32 J (N*D+j*D+v) :=
      ⟨move (by omega) r,move (by omega) r.symm⟩
    simp [b]
  · rw [if_neg r]
    split_ifs <;> omega

theorem pair (a : Room D B R N) (h : u<D) (l : v<D) (J : ℕ) :
    B*changes J D N u v ≤ 514*N := by
  rcases le_total u v with e|e
  · exact common a e l J
  · have w : changes J D N u v = changes J D N v u := by
      unfold changes
      apply sum_congr rfl
      intro i _
      by_cases q : cell J D N i u = cell J D N i v
      · simp [q]
      · simp [q,Ne.symm q]
    rw [w]
    exact common a e h J

theorem compare (a : Room D B R N) (h : u<D) (l : v<D) (J : ℕ) :
    B*col J D N u ≤ B*col J D N v + 514*N := by
  have e : col J D N u ≤ col J D N v + changes J D N u v := by
    unfold col changes
    rw [←sum_add_distrib]
    apply sum_le_sum
    intro j _
    split
    · omega
    · unfold cell bit;split_ifs <;> omega
  exact (Nat.mul_le_mul_left B e).trans (by rw [mul_add]; exact Nat.add_le_add_left (pair a h l J) _)

theorem total (J D N : ℕ) : mass J (N*D) = ∑ v ∈ range D, col J D N v := by
  unfold mass col cell
  rw [GridSpread.blocks,sum_comm]
  simp only [Nat.add_assoc]

theorem upper (a : Room D B R N) (l : v<D) (J : ℕ) :
    B*mass J (N*D) ≤ D*(B*col J D N v+514*N) := by
  rw [total,mul_sum]
  apply (sum_le_sum fun i h => compare a (mem_range.mp h) l J).trans
  simp

theorem lower (a : Room D B R N) (l : v<D) (J : ℕ) :
    D*(B*col J D N v) ≤ B*mass J (N*D)+D*(514*N) := by
  have e := sum_le_sum (s:=range D) fun i h => compare a l (mem_range.mp h) J
  rw [sum_const,card_range,smul_eq_mul,sum_add_distrib,sum_const,card_range,
    smul_eq_mul,←mul_sum,←total] at e
  exact e
#print axioms upper
end
end TimedRows
