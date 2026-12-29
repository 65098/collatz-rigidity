-- Lean 4.19 / 4.30-rc2. Summit20 + main project's Proofs.SummitTripleFailure.
import Summit20
import Proofs.SummitTripleFailure
namespace SummitDoubleFail
open CrossScale Clock24 FloorRoot GuardSwitch GuardSummit GuardRepeat
open StableEntry SummitTripleFailure

theorem later {a d n m i j : Nat} (hm : Family a m)
    (l : i+d≤j) (ne : i<j) (e : run a i=3^n-1) (f : run a j=3^m-1)
    (q : run (3^n-1) d=run (3^m-1) d) : Guard a a := by
  have h : run a (i+d)=run a (j+d) := by rw [shifted,shifted a j,e,f,q]
  have b := congrArg (fun x => run x (j-(i+d))) h
  change run (run a (i+d)) _=run (run a (j+d)) _ at b
  rw [← shifted,← shifted,Nat.add_sub_of_le l,show j+d+(j-(i+d))=j+(j-i) by omega,
    shifted a j,f] at b
  have r : BasinMin (3^m-1) a := ⟨hm.2.1,⟨j,f⟩,hm.2.2.2.2.2.2.2⟩
  exact pass.mpr (basinChecks (by omega : 0<j-i) b.symm r)

theorem common {a d n m : Nat} (x : Family a n) (y : Family a m)
    (hn : 2*d≤n) (hm : 2*d≤m) (ne : n≠m) (q : run (3^n-1) d=run (3^m-1) d) :
    Guard a a := by
  obtain ⟨i,e⟩ := x.2.2.2.2.2.2.1
  obtain ⟨j,f⟩ := y.2.2.2.2.2.2.1
  by_cases h : i≤j
  · have w : i+d<j := Nat.lt_of_not_ge fun b =>
      ne (SummitPacking.window hn hm (Nat.le_refl i) (by omega) h b e f).2
    exact later y (by omega) (by omega) e f q
  have w : j+d<i := Nat.lt_of_not_ge fun b =>
    ne (SummitPacking.window hn hm (by omega : j≤i) b (Nat.le_refl j) (by omega) e f).2
  exact later x (by omega) (by omega) f e q.symm

def Block (n r : Nat) := r=n ∨ r=n+2 ∨ r=n+4 ∨ r=n+6
def Lost (n a r : Nat) := Block n r ∧ Family a r ∧ Fails a r

theorem general (n d : Nat) (pos : 0<d) (hn : 2*d≤n ∧ n%2=1)
    (sync : run (3^n-1) d=run (3^(n+2)-1) d ∧ run (3^n-1) d=run (3^(n+4)-1) d ∧ run (3^n-1) d=run (3^(n+6)-1) d) :
    ∃ a b i j, Lost n a i ∧ Lost n b j ∧ i≠j ∧ a≠b := by
  have val (r : Nat) (p : Block n r) : 2*d≤r ∧ r%2=1 := by unfold Block at p;omega
  have link (r : Nat) (p : Block n r) :
      run (3^n-1) d=run (3^r-1) d := by
    obtain ⟨b,c,d⟩ := sync
    rcases p with rfl|rfl|rfl|rfl
    · rfl
    · exact b
    · exact c
    · exact d
  have skipOne (i : Nat) : ∃ a r, Lost n a r ∧ r≠i := by
    have alt : ∃ u v w, Block n u ∧ Block n v ∧ Block n w ∧
        u≠v ∧ u≠w ∧ v≠w ∧ u≠i ∧ v≠i ∧ w≠i := by
      unfold Block
      by_cases e : n=i
      · exact ⟨n+2,n+4,n+6,by omega⟩
      by_cases h : n+2=i
      · exact ⟨n,n+4,n+6,by omega⟩
      by_cases g : n+4=i
      · exact ⟨n,n+2,n+6,by omega⟩
      exact ⟨n,n+2,n+4,by omega⟩
    obtain ⟨u,v,w,l,m,r,uv,uw,vw,ui,vi,wi⟩ := alt
    have A := val u l
    have B := val v m
    have C := val w r
    obtain ⟨a,s,g,f,y⟩ := pick A.2 B.2 C.2 pos A.1 B.1 C.1 uv uw vw
      ((link u l).symm.trans (link v m)) ((link v m).symm.trans (link w r))
    refine ⟨a,s,⟨?_,f,y⟩,by omega⟩
    unfold Block at *
    omega
  obtain ⟨a,i,x,_⟩ := skipOne 0
  obtain ⟨b,j,y,e⟩ := skipOne i
  refine ⟨a,b,i,j,x,y,Ne.symm e,?_⟩
  intro h
  subst b
  exact x.2.2.1 (common x.2.1 y.2.1 (val i x.1).1 (val j y.1).1 (Ne.symm e)
    ((link i x.1).symm.trans (link j y.1)))
#print axioms common
theorem two (k : Nat) :
    ∃ a b i j, Lost (Summit20.idx k) a i ∧ Lost (Summit20.idx k) b j ∧ i≠j ∧ a≠b :=
  general (Summit20.idx k) 20 (by decide) (by unfold Summit20.idx;omega) (Summit20.sync k)
#print axioms two
end SummitDoubleFail
