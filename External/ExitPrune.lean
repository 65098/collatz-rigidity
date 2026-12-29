import ExitRecord
namespace ExitRecord
open InverseExit FloorVisits CrossScale Clock24 ChargeLanding PrimitiveRoots
open OddCharge WordCover FloorUnion SharedTrace Classical

theorem propagate {L M A B u x b : ℕ} (l : L≤M) (g : A<B)
    (p : matchAt L A u x) (q : Bill M B B x b) : matchAt M B u x := by
  obtain ⟨a,t,f,v⟩ := p
  obtain ⟨d,w,c⟩ := order l g f q
  refine ⟨b,t+d,q,by rw [shifted,v.1,w.1],w.2.1,?_⟩
  intro k h y
  by_cases e : k<t
  · exact v.2.2 k e ⟨g.trans y.1,y.2⟩
  apply w.2.2 (k-t) (by omega)
  rwa [← v.1,← shifted,Nat.add_sub_of_le (by omega)]
def lossAt (R A : ℕ) := ∃ u<R, spoiled u A
def kept (L : ℕ → ℕ) (R A x : ℕ) := ¬lossAt R A ∧ ∃ u<R, matchAt (L A) A u x

theorem once {L : ℕ → ℕ} {R A B x : ℕ} (h : Monotone L)
    (p : kept L R A x) (q : kept L R B x) : A=B := by
  have o {i j : ℕ} (a : kept L R i x) (b : kept L R j x) (d : i<j) : False := by
    obtain ⟨u,w,f⟩ := a.2
    obtain ⟨_,_,_,_,k,_⟩ := b.2
    exact b.1 ⟨u,w,clash (h d.le) d f (propagate (h d.le) d f k)⟩
  rcases lt_trichotomy A B with t|t|t
  · exact False.elim (o p q t)
  · exact t
  · exact False.elim (o q p t)

theorem noRepeat {u A a t i j : ℕ} (p : FirstHigh A u a t) (l : i<j) (h : j<t)
    (z : run u i=run u j) : False := by
  have e : run u (i+(t-j))=a := by
    rw [shifted,z,← shifted,Nat.add_sub_of_le h.le,p.1]
  exact p.2.2 _ (by omega : i+(t-j)<t) (by rw [e];exact p.2.1)
theorem intoTrace {u A q l : ℕ} (p : hit u A q) (b : A<2^l) :
    q≤tally (Trace 1 (fun _ => u)) (2^l) := by
  obtain ⟨a,t,f,rfl⟩ := p
  have v : odds u t=tally (ChargeLanding.active u) t := by
    rw [← billOdd];unfold tally
    congr 1;funext i
    simp only [bit,ChargeLanding.active];split <;> omega
  rw [v,← Nat.one_mul (tally (Trace 1 _) _)]
  apply sumCover _ _ (fun z i => run u i=z)
  · intro i d g
    have o : run u i%2=1 := g
    have k : run u i≤A := le_of_not_gt fun l => f.2.2 i d ⟨l,o⟩
    exact ⟨_,k.trans_lt b,⟨0,by decide,i,rfl⟩,rfl⟩
  · intro z _ _
    apply cover _ (fun _ i => run u i=z)
    · exact fun i _ g => ⟨0,by decide,g⟩
    intro _ _ i e j g x y
    rcases lt_trichotomy i j with d|d|d
    · exact False.elim (noRepeat f d g (x.trans y.symm))
    · exact d
    · exact False.elim (noRepeat f d e (y.trans x.symm))

theorem cost (R l k : ℕ) (h : 9*k≤l) :
    20^k*tally (lossAt R) (2^l) ≤ R*(22*(19^k*2^l)+20^k*(9*k)) := by
  have b (u) : 20^k*tally (spoiled u) (2^l) ≤ 22*(19^k*2^l)+20^k*(9*k) := by
    have e := traceBudget l k 1 (fun _ => u) h
    rw [Nat.mul_one] at e
    exact (Nat.mul_le_mul_left _ (records u _ _ (fun A g _ v => intoTrace v g))).trans e
  let K := (22*(19^k*2^l)+20^k*(9*k))/20^k
  have m : tally (lossAt R) (2^l) ≤ K*tally (fun _ => True) R := by
    apply sumCover _ _ spoiled
    · rintro A _ ⟨u,y,g⟩;exact ⟨u,y,trivial,g⟩
    · intro u _ _
      exact (Nat.le_div_iff_mul_le (by positivity : 0<20^k)).mpr (by rw [Nat.mul_comm];exact b u)
  have e (n) : tally (fun _ => True) n=n := by
    unfold tally;induction n with
    | zero => rfl
    | succ n ih => rw [bill,ih];simp [bit]
  rw [e] at m
  apply le_trans (Nat.mul_le_mul_left _ m)
  rw [Nat.mul_comm K,Nat.mul_left_comm]
  exact Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)
#print axioms once
#print axioms cost
end ExitRecord
