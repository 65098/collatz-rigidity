-- Lean 4.19.0. Requires MobileTail, InverseExit, PrimitiveRoots.
import MobileTail
import InverseExit

namespace SharedGate
open CrossScale Clock24 GateTest ChargeLanding FloorVisits InverseExit
open PrimitiveRoots MobileTail OddCharge WordCover Classical

def HighFloor (B w : Nat) :=
  ∀ v i, v%3≠0 → run v i=w → B<v

-- No bound on the two meeting times and no assumption about cycles.
def Link (B x u : Nat) :=
  x%3≠0 ∧ u%3≠0 ∧ ∃ i j, run x i=run u j ∧ HighFloor B (run x i)

theorem before {B x i : Nat} (h : HighFloor B (run x i)) (p : x%3≠0)
    (j : Nat) (l : j≤i) : B<run x j := by
  apply h _ (i-j) (GateTest.unit _ _ p)
  rw [← shifted,Nat.add_sub_of_le l]

theorem project {B x u z t i j : Nat} (p : x%3≠0) (q : u%3≠0)
    (e : run x i=run u j) (h : HighFloor B (run x i))
    (a : Landing B x z t) :
    i<t ∧ Landing B u z (j+(t-i)) ∧
      odds x t + odds u j = odds u (j+(t-i)) + odds x i := by
  have l : i<t := by
    apply Nat.lt_of_not_ge
    intro b
    have k := before h p t b
    rw [a.1] at k
    exact Nat.not_lt_of_ge a.2.1 k
  have r : Landing B (run u j) z (t-i) := by
    rw [← e]
    exact (FloorVisits.label (r:=0) a (Nat.le_of_lt l)).1
  have f := splitOdds x i (t-i)
  rw [Nat.add_sub_of_le (by omega),e] at f
  refine ⟨l,⟨by rw [shifted,r.1],a.2.1,?_⟩,by rw [splitOdds];omega⟩
  intro k v
  by_cases s : k≤j
  · rw [e] at h
    exact before h q k s
  · have d := r.2.2 (k-j) (by omega)
    rwa [← shifted,Nat.add_sub_of_le (by omega)] at d

theorem common {B x y u z v t n : Nat}
    (p : Link B x u) (q : Link B y u) (a : Landing B x z t) (b : Landing B y v n) :
    z=v := by
  obtain ⟨p,l,i,j,e,h⟩ := p
  obtain ⟨q,r,k,m,f,g⟩ := q
  exact (lowUnique (project p l e h a).2.1 (project q r f g b).2.1).2

def Paid (B n N u i : Nat) :=
  Link B (N+i) u ∧ ∃ z, Arrive B n N z i

theorem fiber (B n N W u : Nat) (cap : 2*n≤B) (size : n*(2*N)<B*W) :
    tally (Paid B n N u) N ≤ (2*W)*(n+1) := by
  by_cases e : ∃ i, Paid B n N u i
  · obtain ⟨i,g,z,t,_,p⟩ := e
    apply Nat.le_trans _ (perTarget B n N z W cap size)
    unfold tally
    apply HubVariance.mono
    intro k _
    by_cases b : Paid B n N u k
    · obtain ⟨f,v,j,a,r⟩ := b
      have c : Arrive B n N z k := ⟨j,a,by rwa [common g f p r]⟩
      rw [bit,bit,if_pos c]
      split <;> omega
    · simp [bit,b]
  · have h (i : Nat) : ¬Paid B n N u i := fun s => e ⟨i,s⟩
    simp only [tally,bit,if_neg (h _),Competition.empty,Nat.zero_le]

theorem batch (B n N W m : Nat) (U : Nat → Nat) (cap : 2*n≤B)
    (size : n*(2*N)<B*W) :
    tally (fun i => ∃ j<m, Paid B n N (U j) i) N ≤ 2*W*(n+1)*m := by
  have l (k : Nat) : tally (fun _ => True) k=k := by
    unfold tally
    induction k with
    | zero => rfl
    | succ k ih => rw [bill,ih];simp [bit]
  conv => rhs; rhs; rw [← l m]
  apply sumCover _ _ (fun j i => Paid B n N (U j) i)
  · rintro i _ ⟨j,h,p⟩
    exact ⟨j,h,trivial,p⟩
  · intro j _ _
    exact fiber _ _ _ _ _ cap size
#print axioms project
#print axioms batch
end SharedGate
