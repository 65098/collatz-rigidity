-- Lean 4.19.0 / 4.30.0-rc2. Uses MinLanding, SpineFan, ExitDeadline.
-- A list of m doubling chains costs at most m labels, even for roots above B.
import MinLanding
import SpineFan
namespace ChainTrace
open CrossScale Clock24 FloorRoot PrimitiveRoots PortMinimum OddCharge WordCover
open FloorUnion Classical FloorVisits MobileTail ExitDeadline ResidueBranch

def High (w B x : Nat) := ∃ j u, Min w j u ∧ Hits (2^j*w) x ∧
    ((x%3≠0 ∧ B<u) ∨ 3*B+1<2*u)

def Outcome (w B z : Nat) := ∃ j, B<2^j*w ∧ Tag B z (2^j*w)

theorem project {w B x z t : Nat} (h : High w B x) (e : Landing B x z t) :
    Outcome w B z := by
  obtain ⟨j,u,p,⟨n,g⟩,v⟩ := h
  have l (i : Nat) (s : i≤n) : B<run x i := by
    rcases v with ⟨a,b⟩|b
    · exact Nat.lt_of_lt_of_le b (MinCount.floor p a g s)
    · have := SpineFan.smallAncestor p (n:=n-i) (y:=run x i)
        (by rw [← shifted,Nat.add_sub_of_le s,g])
      omega
  have small : n≤t := Nat.le_of_not_gt fun c =>
    Nat.not_le_of_gt (l t (by omega)) (by rw [e.1];exact e.2.1)
  exact ⟨j,by rw [← g];exact l _ (Nat.le_refl _),t-n,by rw [← g];exact (label (r:=0) e small).1⟩

theorem up {w B j k z : Nat} (g : B<2^j*w) (p : Tag B z (2^j*w)) (h : j≤k) :
    Tag B z (2^k*w) := by
  have pos : 0<w := by by_cases t : w=0; · simp [t] at g
                       omega
  have a := MinLanding.descend pos h
  obtain ⟨r,e⟩ := p
  refine ⟨k-j+r,by rw [shifted,a.1,e.1],e.2.1,?_⟩
  intro i c
  by_cases s : i<k-j
  · exact Nat.lt_trans g (a.2.2 i s)
  · have t := e.2.2 (i-(k-j)) (by omega)
    rwa [← a.1,← shifted,Nat.add_sub_of_le (by omega)] at t

theorem single {w B z v : Nat} (p : Outcome w B z) (q : Outcome w B v) : z=v := by
  obtain ⟨j,l,y⟩ := p
  obtain ⟨k,r,b⟩ := q
  obtain ⟨i,a⟩ := up l y (k:=j+k) (by omega)
  obtain ⟨t,f⟩ := up r b (k:=j+k) (by omega)
  exact (InverseExit.lowUnique a f).2

def Support (B M : Nat) (U : Nat → Nat) (z : Nat) :=
  ∃ i<M, Outcome (U i) B z

theorem labels (B M : Nat) (U : Nat → Nat) :
    tally (Support B M U) (B+1) ≤ M := by
  apply cover _ (fun i z => Outcome (U i) B z)
  · exact fun _ _ h => h
  · exact fun _ _ _ _ _ _ p q => single p q

-- S may be chosen after the shell. This includes non-landing and late sources.
def Cost (D k m T W R : Nat) :=
  m*budget (D+1) k T + 20^k*(2*W*(T+1)*R)

theorem sparse (D k m T B W R : Nat) (S P : Nat → Prop)
    (ok : ∀ x z t, P x → Landing B x z t → S z)
    (few : tally S (B+1) ≤ R)
    (p : 2≤k) (dep : m*(k-1)+9*k≤D+1) (time : T=m*(9*k))
    (cap : 2*T<2^(D+1-m*(k-1))) (cut : 2^(D+1-m*(k-1))≤B+1)
    (size : T*(2*2^D)<B*W) :
    20^k*tally (fun i => P (2^D+i)) (2^D) ≤ Cost D k m T W R := by
  let N := 2^D
  let Q := fun i => ∃ z, S z ∧ Arrive B T N z i
  have q : tally Q N ≤ 2*W*(T+1)*tally S (B+1) := by
    apply sumCover _ _ (Arrive B T N)
    · rintro i _ ⟨z,u,t,b,e⟩
      exact ⟨z,by have := e.2.1;omega,u,t,b,e⟩
    · exact fun _ _ _ => perTarget _ _ _ _ _ (by omega) size
  have both : tally (fun i => P (N+i)) N ≤
      tally (Late N T (D+1-m*(k-1))) N+tally Q N := by
    unfold tally;rw [← TripleAverage.add]
    apply HubVariance.mono
    intro i _
    by_cases s : P (N+i)
    · rcases firstOrLate (n:=T) (i:=i) cut with ⟨z,t,g,y⟩|v
      · have u : Q i := ⟨z,ok _ _ _ s y,t,g,y⟩
        simp [bit,s,u]
      · change Late N T (D+1-m*(k-1)) i at v
        simp [bit,s,v]
    · simp [bit,s]
  have w := schedule D k m T p dep cap (by omega)
  rw [← time] at w
  apply Nat.le_trans (Nat.mul_le_mul_left _ both)
  rw [Nat.mul_add]
  exact Nat.add_le_add w (Nat.mul_le_mul_left _ (Nat.le_trans q (Nat.mul_le_mul_left _ few)))

theorem many (D k m T B W M : Nat) (U : Nat → Nat)
    (p : 2≤k) (dep : m*(k-1)+9*k≤D+1) (time : T=m*(9*k))
    (cap : 2*T<2^(D+1-m*(k-1))) (cut : 2^(D+1-m*(k-1))≤B+1)
    (size : T*(2*2^D)<B*W) :
    20^k*tally (fun i => ∃ r<M, High (U r) B (2^D+i)) (2^D) ≤ Cost D k m T W M := by
  apply sparse D k m T B W M (Support B M U) (fun x => ∃ r<M, High (U r) B x)
    _ (labels B M U) p dep time cap cut size
  rintro x z t ⟨r,g,h⟩ e
  exact ⟨r,g,project h e⟩

#print axioms project
#print axioms single
#print axioms labels
#print axioms sparse
#print axioms many
end ChainTrace
