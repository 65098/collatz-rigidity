-- Lean 4.19 / 4.30-rc2. A coarse colour persists only at a cost on finer shells.
import Proofs.TurnBudget
namespace OrbitMix
open TurnBudget OrbitTurn GateTest PrimitiveRoots FloorUnion WordCover Classical OddCharge
def Leak (N L n : Nat) := N≤n ∧ Converges n ∧ ¬Converges (n/L)
def Clear {N q R : Nat} (net : Net N q R) (x : Nat) :=
  Converges (N+x) ∧ ∀ i<q, ¬Fault N (net.path i x)

theorem all {N q R x : Nat} {net : Net N q R} (l : x<N) (c : Clear net x) :
    ∀ i<q, Converges (net.path i x) := by
  intro i h
  induction i with
  | zero => rw [net.start x l];exact c.1
  | succ i ih =>
    apply Classical.byContradiction
    intro f
    exact c.2 i (by omega) ⟨(net.inside i (by omega) x l).1,_,net.step i h x l,
      fun e => f (e.mp (ih (by omega)))⟩

theorem visits {N q R K L x : Nat} (net : Net N q R) (eq : N=L*K)
    (size : 2*R<L) (l : x<N) (c : Clear net x) :
    tally (fun y => ¬Converges (K+y)) K ≤ tally (fun i => Leak N L (net.path i x)) q := by
  rw [← Nat.one_mul (tally _ q)]
  apply sumCover _ _ (fun i y => net.path i x/L=K+y)
  · intro y h v
    have b := Nat.mul_le_mul_left L h
    rw [Nat.mul_succ] at b
    obtain ⟨i,r,m,n⟩ := net.mesh x l (L*y+R) (by omega) (by omega) (by omega)
    have h1 : net.path i x/L=K+y := by
      have p : 0<L := by omega
      apply Nat.le_antisymm
      · apply Nat.le_of_lt_succ
        rw [Nat.div_lt_iff_lt_mul p,Nat.succ_mul,Nat.add_mul,Nat.mul_comm K,Nat.mul_comm y]
        omega
      rw [Nat.le_div_iff_mul_le p,Nat.add_mul,Nat.mul_comm K,Nat.mul_comm y]
      omega
    exact ⟨i,r,⟨(net.inside i r x l).1,all l c i r,by rwa [h1]⟩,h1⟩
  intro i _ _
  apply cover _ (fun _ y => net.path i x/L=K+y)
  · exact fun _ _ h => ⟨0,by decide,h⟩
  intro _ _ _ _ _ _ a b
  omega

theorem mix {N q R K L : Nat} (net : Net N q R) (eq : N=L*K) (size : 2*R<L) :
    tally (fun y => ¬Converges (K+y)) K * tally (Clear net) N ≤
    q*(6*tally (Leak N L) (2*N)) := by
  unfold tally
  rw [← TripleAverage.scale]
  refine Nat.le_trans (m:=bill (fun x => bill (fun i => bit (Leak N L (net.path i x))) q) N) ?_ ?_
  · apply HubVariance.mono
    intro x l
    by_cases c : Clear net x
    · rw [show bit (Clear net x)=1 by simp [bit,c],Nat.mul_one]
      exact visits net eq size l c
    simp [bit,c]
  rw [TripleAverage.swap (fun x i => bit (Leak N L (net.path i x)))]
  have u (n m : Nat) : bill (fun _ => m) n=n*m := by
    induction n with
    | zero => simp [bill]
    | succ n h => rw [bill,h,Nat.succ_mul]
  rw [← u q]
  apply HubVariance.mono
  intro i b
  apply sumCover (fun x => Leak N L (net.path i x)) _ (fun y x => net.path i x=y)
  · exact fun x l p => ⟨_,(net.inside i b x l).2,p,rfl⟩
  exact fun y _ _ => net.thin i b y

theorem clearCost {N q R : Nat} (net : Net N q R) (big : 2≤N) :
    tally (fun x => Converges (N+x)) N ≤ tally (Clear net) N + 6*q*(6*B N+3) := by
  let P := fun x => ∃ i<q, Fault N (net.path i x)
  have a : tally P N ≤ 6*tally (Fault N) (2*N)*tally (fun _ => True) q := by
    apply sumCover _ _ (fun i x => Fault N (net.path i x))
    · intro x _ h
      obtain ⟨i,b,v⟩ := h
      exact ⟨i,b,trivial,v⟩
    · intro i b _
      apply sumCover _ _ (fun y x => net.path i x=y)
      · exact fun x l p => ⟨_,(net.inside i b x l).2,p,rfl⟩
      exact fun y _ _ => net.thin i b y
  have flat (n : Nat) : tally (fun _ => True) n=n := by
    unfold tally
    induction n with
    | zero => rfl
    | succ n ih => rw [bill,ih];simp [bit]
  rw [flat,Nat.mul_right_comm] at a
  refine Nat.le_trans ?_ (Nat.add_le_add_left (Nat.le_trans a
    (Nat.mul_le_mul_left _ (OrbitTurn.cost N big))) _)
  unfold tally
  rw [← TripleAverage.add]
  apply HubVariance.mono
  intro x _
  by_cases f : P x
  · simp [bit,f];split <;> omega
  have v : Clear net x ↔ Converges (N+x) := by
    exact ⟨fun h => h.1,fun h => ⟨h,fun i l t => f ⟨i,l,t⟩⟩⟩
  simp [bit,f,v]

theorem bound {N q R K L c : Nat} (net : Net N q R) (eq : N=L*K) (size : 2*R<L)
    (big : 2≤N) (small : q≤64*K)
    (yes : N≤c*tally (fun x => Converges (N+x)) N)
    (no : K≤c*tally (fun y => ¬Converges (K+y)) K) :
    N ≤ c*(384*c*tally (Leak N L) (2*N) + 6*q*(6*B N+3)) := by
  have a : tally (Clear net) N ≤ 384*c*tally (Leak N L) (2*N) := by
    apply Nat.le_of_mul_le_mul_left _ (by by_cases h : K=0; · simp [h] at eq;omega
                                          omega : 0<K)
    apply Nat.le_trans (Nat.mul_le_mul_right _ no)
    rw [Nat.mul_assoc]
    apply Nat.le_trans (Nat.mul_le_mul_left c (mix net eq size))
    apply Nat.le_trans (Nat.mul_le_mul_left c (Nat.mul_le_mul_right _ small))
    apply Nat.le_of_eq
    rw [show 384=64*6 by decide];ac_rfl
  exact Nat.le_trans yes (Nat.mul_le_mul_left _ (Nat.le_trans (clearCost net big)
    (Nat.add_le_add_right a _)))
#print axioms bound
end OrbitMix
