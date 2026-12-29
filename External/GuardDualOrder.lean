-- Lean 4.30.0-rc2. Every column and both arms have the same strict order.
import GuardDualStrip
namespace GuardDualOrder
open GuardDualTable GuardDualSync GuardDualLine GuardDualStrip ForestGateFamily ForestDualGate
open GateTest Finset Classical Filter FloorVisits Clock24 IslandPortGateDest
noncomputable section
variable {n : ℕ} {S : Finset ℕ} {D : ℕ → Data n}
def Z (D : Data n) (j : Fin (n+1)) (x : ℕ) :=
  3^o D j*(x+add D j)/2^D.m j+L D j
def V (D : Data n) (j : Fin (n+1)) (x : ℕ) :=
  3^p D j*(x+add D j+1)/2^D.t j+R D j
theorem representation (g : Grid S D) {i k} (u : i∈S) (v : k∈S) (j : Fin (n+1)) :
    (D i).z j=Z (D k) j (low (D i)) ∧ (D i).v j=V (D k) j (low (D i)) := by
  obtain ⟨a,b,c,e,f⟩ := g.1.2.1 i u k v j
  obtain ⟨m,h⟩ := g.2 i u k v
  have y : X (D i) j=low (D i)+add (D k) j := by
    rw [GuardDualStrip.split (g.1.1 i u),add,m,a];rfl
  obtain ⟨_,_,l,r,_⟩ := (g.1.1 i u).2 j
  have z : (D i).z j=3^o (D i) j*X (D i) j/2^(D i).m j+L (D i) j := (diff l rfl).1
  have w : (D i).v j=3^p (D i) j*(X (D i) j+1)/2^(D i).t j+R (D i) j := (diff r rfl).1
  rw [e,y,b,(h j).1] at z
  rw [f,y,c,(h j).2.1] at w
  exact ⟨z,w⟩
theorem strict (g : Grid S D) {i k} (u : i∈S) (v : k∈S) (q : i≠k)
    (e : low (D i)≤low (D k)) (j : Fin (n+1)) :
    (D i).z j<(D k).z j ∧ (D i).v j<(D k).v j := by
  obtain ⟨a,_,b⟩ := g.1.2.2 i u k v q j j
  obtain ⟨l,r⟩ := representation g u v j
  obtain ⟨m,t⟩ := representation g v v j
  refine ⟨lt_of_le_of_ne ?_ (fun h => a (congrArg (dest n) h)),lt_of_le_of_ne ?_ b⟩
  · rw [l,m];unfold Z;gcongr
  rw [r,t];unfold V;gcongr
theorem distinct (g : Grid S D) : Set.InjOn (fun i => low (D i)) S := by
  intro i u k v e
  by_contra q
  exact (strict g u v q e.le 0).1.not_ge (strict g v u (Ne.symm q) e.ge 0).1.le
theorem predict (g : Grid S D) {i k} (u : i∈S) (v : k∈S) (j : Fin (n+1)) :
    dst (D i) j+left (D k) j=pred (D k) j (src (D i) j)+delta (D k) j := by
  obtain ⟨_,b,c,e,f⟩ := g.1.2.1 i u k v j
  have z := (label (g.1.1 i u) j).1
  have a : A (D i) j=A (D k) j := by rw [A,c,e];rfl
  have h : B (D i) j=B (D k) j := by rw [B,b,f];rfl
  have l : left (D i) j=left (D k) j := by rw [left,a,h,e,f];rfl
  rw [l,((g.2 i u k v).2 j).2.2,pred,big,small,a,h] at z
  exact z
theorem contract (g : Grid S D) {i k} (u : i∈S) (v : k∈S) (q : i≠k)
    (e : low (D i)≤low (D k)) (j : Fin (n+1)) :
    dst (D i) j<dst (D k) j ∧ src (D i) j<src (D k) j ∧
    dst (D k) j-dst (D i) j≤src (D k) j-src (D i) j := by
  obtain ⟨a,b⟩ := strict g u v q e j
  obtain ⟨_,m,t,o1,p1⟩ := g.1.2.1 i u k v j
  have z : dst (D i) j<dst (D k) j ∧ src (D i) j<src (D k) j := by
    unfold dst src A B
    rw [m,t,o1,p1]
    split <;> exact ⟨by assumption,by assumption⟩
  obtain ⟨l,r⟩ := z
  refine ⟨l,r,?_⟩
  have h := predict g u v j
  have y := predict g v v j
  have f {a b x t : ℕ} (p : 0<b) (w : a≤b) (d : x≤t) :
      a*t/b≤a*x/b+(t-x) := by
    have c := (Nat.div_lt_iff_lt_mul p).mp (Nat.lt_succ_self (a*x/b))
    rw [Nat.succ_mul] at c
    apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul p,Nat.succ_mul,add_mul]
    have m := Nat.mul_le_mul_left a (le_of_eq (Nat.add_sub_of_le d).symm)
    rw [mul_add] at m
    linarith only [c,m,Nat.mul_le_mul_right (t-x) w]
  have z : pred (D k) j (src (D k) j) ≤ pred (D k) j (src (D i) j)+
      (src (D k) j-src (D i) j) :=
    f (by unfold big A B;positivity) ((min_le_left ..).trans (le_max_left ..)) r.le
  omega
#print axioms representation
#print axioms contract
end
end GuardDualOrder
