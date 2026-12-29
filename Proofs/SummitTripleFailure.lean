import Proofs.SummitDichotomy
import Proofs.SummitTriple

namespace SummitTripleFailure
open GuardSummit GuardSwitch CrossScale Clock24 FloorRoot StableEntry
open SummitDichotomy SummitConflict

def Fails (a n : Nat) :=
  ¬Guard a a ∧ Check a n ∧ a.log2<n ∧ ∃ s>n, ¬Check a s

theorem deeper {a n : Nat} (x : Family a n) (g : ¬Guard a a) : Fails a n := by
  have no : ¬∀ d, Check a d := fun p => g (pass.mpr p)
  obtain ⟨s,f⟩ := Classical.not_forall.mp no
  have h := x.2.2.2.2.2.1
  have l : n<s := Nat.lt_of_not_ge fun e => f (finite h s e)
  have r : a.log2<n := (Nat.log2_lt (by have := x.1;omega : a≠0)).mpr x.2.2.1
  exact ⟨g,finite h n (Nat.le_refl _),r,s,l,f⟩

theorem same {a b n m d : Nat} (x : Family a n) (y : Family b m)
    (p : run (3^n-1) d=run (3^m-1) d) (ga : Guard a a) (gb : Guard b b) : a=b := by
  obtain ⟨i,h⟩ := x.2.2.2.2.2.2.1
  obtain ⟨j,g⟩ := y.2.2.2.2.2.2.1
  have e : run a (i+d)=run b (j+d) := by rw [shifted,shifted b,h,g,p]
  exact Nat.le_antisymm (ga _ b _ y.2.1 e.symm) (gb _ a _ x.2.1 e)

/-- Three guarded roots would coincide, forcing one orbit to visit all
three summits before they merge. -/
theorem clash {a b c d n m k : Nat} (x : Family a n) (y : Family b m) (z : Family c k)
    (hn : 2*d≤n) (hm : 2*d≤m) (hk : 2*d≤k) (nm : n≠m) (nk : n≠k) (mk : m≠k)
    (p : run (3^n-1) d=run (3^m-1) d) (q : run (3^m-1) d=run (3^k-1) d) :
    Fails a n ∨ Fails b m ∨ Fails c k := by
  by_cases ga : Guard a a
  · by_cases gb : Guard b b
    · by_cases gc : Guard c c
      · have ab := same x y p ga gb
        have bc := same y z q gb gc
        subst c
        subst b
        exact False.elim (SummitTripleGeneral.impossible hn hm hk nm nk mk p q
          x.2.2.2.2.2.2.1 y.2.2.2.2.2.2.1 z.2.2.2.2.2.2.1)
      · exact .inr (.inr (deeper z gc))
    · exact .inr (.inl (deeper y gb))
  · exact .inl (deeper x ga)

private theorem pickAt {d n m k : Nat} (on' : n%2=1) (om : m%2=1) (ok : k%2=1)
    (pn : 3≤n) (pm : 3≤m) (pk : 3≤k)
    (hn : 2*d≤n) (hm : 2*d≤m) (hk : 2*d≤k) (nm : n≠m) (nk : n≠k) (mk : m≠k)
    (p : run (3^n-1) d=run (3^m-1) d) (q : run (3^m-1) d=run (3^k-1) d) :
    ∃ a v, (v=n ∨ v=m ∨ v=k) ∧ Family a v ∧ Fails a v := by
  obtain ⟨a,x⟩ := summit on' pn
  obtain ⟨b,y⟩ := summit om pm
  obtain ⟨c,z⟩ := summit ok pk
  rcases clash x y z hn hm hk nm nk mk p q with f|f|f
  · exact ⟨a,n,.inl rfl,x,f⟩
  · exact ⟨b,m,.inr (.inl rfl),y,f⟩
  · exact ⟨c,k,.inr (.inr rfl),z,f⟩

theorem pick {d n m k : Nat} (on' : n%2=1) (om : m%2=1) (ok : k%2=1) (pos : 0<d)
    (hn : 2*d≤n) (hm : 2*d≤m) (hk : 2*d≤k) (nm : n≠m) (nk : n≠k) (mk : m≠k)
    (p : run (3^n-1) d=run (3^m-1) d) (q : run (3^m-1) d=run (3^k-1) d) :
    ∃ a v, (v=n ∨ v=m ∨ v=k) ∧ Family a v ∧ Fails a v := by
  exact pickAt on' om ok (by omega) (by omega) (by omega) hn hm hk nm nk mk p q

def Triples := ∀ L, ∃ d n m k : Nat,
    L<n ∧ L<m ∧ L<k ∧ n%2=1 ∧ m%2=1 ∧ k%2=1 ∧
    2*d≤n ∧ 2*d≤m ∧ 2*d≤k ∧ n≠m ∧ n≠k ∧ m≠k ∧
    run (3^n-1) d=run (3^m-1) d ∧ run (3^m-1) d=run (3^k-1) d

theorem failures (h : Triples) : Failures := by
  intro B
  obtain ⟨L,g⟩ := PairTrace.bound (fun a n => BadEnd a ∧ Family a n) ceiling B
  obtain ⟨d,n,m,k,pn,pm,pk,on',om,ok,hn,hm,hk,nm,nk,mk,p,q⟩ := h (L+2)
  obtain ⟨a,v,w,x,f⟩ := pickAt on' om ok (by omega) (by omega) (by omega) hn hm hk nm nk mk p q
  have l : L<v := by omega
  have b : B<a := Nat.lt_of_not_ge fun le => Nat.not_le_of_gt l (g a le v ⟨.inl f.1,x⟩)
  exact ⟨a,b,⟨x.2.2.2.1,x.2.2.2.2.1⟩,v,x,f.2.2⟩

end SummitTripleFailure
