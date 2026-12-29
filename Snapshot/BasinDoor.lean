-- Lean 4.19 / 4.30-rc2. Proofs.GuardRepeat, PortTable, RiseExact.
import Proofs.GuardRepeat
import PortTable
import RiseExact
namespace BasinDoor
open CrossScale Clock24 GateTest FloorRoot GuardRepeat LastOdd StableEntry

def First (c b n : Nat) := Hits (run b n) c ∧ ∀ i<n, ¬Hits (run b i) c

theorem first {c b z : Nat} (m : BasinMin c b) (low : ∀ w, Hits w c → z≤w)
    (gap : b<z) : ∃ n, First c b (n+1) := by
  obtain ⟨s,e⟩ := m.2.1
  obtain ⟨n,h,g⟩ := FloorUnion.least (P:=fun i => Hits (run b i) c)
    ⟨s,0,by rw [e,run]⟩
  cases n with
  | zero => exact False.elim (Nat.not_le_of_gt gap (low b h))
  | succ n => exact ⟨n,h,fun i l p => Nat.not_le_of_gt l (g i p)⟩

theorem fork {c b z t n : Nat} (p : 0<t) (e : run c t=c)
    (m : BasinMin c b) (low : ∀ w, Hits w c → z≤w) (f : First c b (n+1)) :
    let W := run b (n+1)
    (W%9=2 ∨ W%9=8) ∧
    ((3*run b n+1=2*W ∧ Hits (2*W) c) ∨
     (run b n=2*W ∧ 3*z+1≤2*W)) := by
  obtain ⟨j,h⟩ := f.1
  let v := run c (j+(t-1))
  have q : T v=run b (n+1) := by
    change run c (j+(t-1)+1)=_
    rw [show j+(t-1)+1=t+j by omega,shifted,e,h]
  have r : T (run b n)=run b (n+1) := rfl
  have d : v≠run b n := fun a => f.2 n (by omega) ⟨_,a⟩
  have ub := GateTest.unit b n m.1
  have uc : c%3≠0 := by
    obtain ⟨i,y⟩ := m.2.1
    exact y ▸ GateTest.unit b i m.1
  have uv : v%3≠0 := GateTest.unit _ _ uc
  have l := low v ⟨_,rfl⟩
  rcases ForkCollision.twoArms q r d with w|w
  · exact ⟨(ForkCollision.unitArms w.2.2.1).mp uv,.inr ⟨w.2.2.2,by omega⟩⟩
  · exact ⟨(ForkCollision.unitArms w.2.2.1).mp ub,.inl ⟨w.2.2.1,_,w.2.2.2⟩⟩

theorem phases {W s u : Nat} (r : W%9=2 ∨ W%9=8) (q : Port W s u) :
    (W%9=2 ∧ (s%6=0 ∨ s%6=2)) ∨ (W%9=8 ∧ (s%6=0 ∨ s%6=4)) := by
  have a := (valid W s).mp ⟨u,q⟩
  rw [Nat.mul_mod,PortTable.residues] at a
  have g : s%6=0 ∨ s%6=1 ∨ s%6=2 ∨ s%6=3 ∨ s%6=4 ∨ s%6=5 := by omega
  rcases g with e|e|e|e|e|e <;> rw [e] at a <;> omega

theorem reach {c b z t n : Nat} (p : 0<t) (e : run c t=c) (m : BasinMin c b)
    (low : ∀ w, Hits w c → z≤w) (gap : b<z) (f : First c b (n+1)) :
    let W := run b (n+1)
    ∃ s u, At W b (n+1) s u ∧ s%2=0 ∧
      ((s=0 ∧ Hits (2*W) c) ∨
       (3*z+1≤2*W ∧ ((W%9=2 ∧ 2≤s ∧ 6*z<2^s*W) ∨
        (W%9=8 ∧ 4≤s ∧ 24*z<2^s*W)))) := by
  let W := run b (n+1)
  have l : z≤W := low _ f.1
  obtain ⟨r,g⟩ := fork p e m low f
  rcases LastOdd.split m.1 (show run b (n+1)=W from rfl) with h|⟨s,u,q⟩
  · have := Nat.le_mul_of_pos_left W (by exact Nat.pow_pos (by decide : 0<2) : 0<2^(n+1))
    omega
  have a := phases r q.1
  refine ⟨s,u,q,by omega,?_⟩
  change (s=0 ∧ Hits (2*W) c) ∨ (3*z+1≤2*W ∧ ((W%9=2 ∧ 2≤s ∧ 6*z<2^s*W) ∨ (W%9=8 ∧ 4≤s ∧ 24*z<2^s*W)))
  by_cases y : s=0
  · obtain ⟨o,i,b0,v⟩ := q
    rw [show i=n by omega] at b0
    have := o.1
    exact .inl ⟨y,(g.resolve_right (by omega)).2⟩
  · have k := (LastOdd.path q).2 1 (by omega)
    rw [show n+1-1=n by omega,Nat.pow_one] at k
    have w : 3*z+1≤2*W := (g.resolve_left (by unfold W at *;omega)).2
    right
    refine ⟨w,?_⟩
    by_cases h : W%9=2
    · have := Nat.mul_le_mul_right W (Nat.pow_le_pow_right (by decide : 0<2) (by omega : 2≤s))
      exact .inl ⟨h,by omega,by omega⟩
    · have := Nat.mul_le_mul_right W (Nat.pow_le_pow_right (by decide : 0<2) (by omega : 4≤s))
      exact .inr ⟨by omega,by omega,by omega⟩
#print axioms reach
end BasinDoor
