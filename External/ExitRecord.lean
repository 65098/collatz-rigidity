-- Lean 4.30.0-rc2. Multiple moving gates, no restriction on the post-landing length.
import ActiveExit
import SharedTrace
namespace ExitRecord
open InverseExit FloorVisits CrossScale Clock24 ChargeLanding PrimitiveRoots
open OddCharge WordCover FloorUnion SharedTrace Classical

def hit (u A q : ℕ) := ∃ a t, FirstHigh A u a t ∧ odds u t=q

def spoiled (u A : ℕ) := ∃ i<A, ∃ p q, hit u i p ∧ hit u A q ∧ A+p≤ i+q

def matchAt (L A u x : ℕ) := ∃ a t, Bill L A A x a ∧ FirstHigh A u a t

theorem later {A B y a b i j : ℕ} (l : A≤B)
    (p : FirstHigh A y a i) (q : FirstHigh B y b j) : i≤j := by
  by_contra! h
  apply p.2.2 j h;rw [q.1]
  exact ⟨l.trans_lt q.2.1.1,q.2.1.2⟩
theorem again {y a b i j B : ℕ} (p : run y i=a) (q : FirstHigh B y b j) (h : i≤j) :
    FirstHigh B a b (j-i) := by
  subst a
  refine ⟨by rw [←shifted,Nat.add_sub_of_le h,q.1],q.2.1,?_⟩
  intro r b
  rw [← shifted];exact q.2.2 _ (by omega)
theorem hitMono {u A B p q : ℕ} (l : A≤B) (e : hit u A p) (f : hit u B q) :
    p≤q := by
  obtain ⟨a,t,w,rfl⟩ := e
  obtain ⟨b,j,z,rfl⟩ := f
  have h := later l w z
  have m := splitOdds u t (j-t)
  rw [Nat.add_sub_of_le h] at m;omega

theorem order {L M A B x a b : ℕ} (l : L≤M) (g : A<B)
    (p : Bill L A A x a) (q : Bill M B B x b) :
    ∃ d, FirstHigh B a b d ∧ B=A+odds a d := by
  obtain ⟨z,i,t,f,v,r⟩ := p
  obtain ⟨y,j,s,h,e,u⟩ := q
  have w : j≤ i := by
    by_contra! o
    have k := h.2.2 i o
    rw [f.1] at k;have := f.2.1;omega
  have m := splitOdds x i t
  have n := splitOdds x j s
  rw [f.1,r] at m
  rw [h.1,u] at n
  have d : i+t<j+s := by
    by_contra! c
    have a := splitOdds x (j+s) (i+t-(j+s))
    rw [Nat.add_sub_of_le c] at a;omega
  have yb : run y (i+t-j)=a := by rw [← h.1,← shifted,Nat.add_sub_of_le (by omega),shifted,f.1,v.1]
  refine ⟨s-(i+t-j),again yb e (by omega),?_⟩
  have k := splitOdds y (i+t-j) (s-(i+t-j))
  rw [Nat.add_sub_of_le (by omega),yb] at k
  have z := splitOdds x j (i+t-j)
  rw [Nat.add_sub_of_le (by omega),h.1] at z;omega

theorem clash {L M A B u x : ℕ} (l : L≤M) (g : A<B)
    (p : matchAt L A u x) (q : matchAt M B u x) : spoiled u B := by
  obtain ⟨a,t,f,v⟩ := p
  obtain ⟨b,s,h,e⟩ := q
  obtain ⟨d,w,c⟩ := order l g f h
  have r := later g.le v e
  have m := (highUnique w (again v.1 e r)).1
  have z := splitOdds u t (s-t)
  rw [Nat.add_sub_of_le r,v.1] at z
  refine ⟨A,g,_,_,⟨_,_,v,rfl⟩,⟨_,_,e,rfl⟩,?_⟩
  rw [m] at c;omega

theorem extend (P : ℕ → Prop) (a n : ℕ) : tally P (a+n) ≤ tally P a+n := by
  induction n with
  | zero => simp
  | succ n ih =>
    unfold tally at *
    rw [← Nat.add_assoc,bill]
    have w : bit (P (a+n))≤1 := by unfold bit;split <;> omega
    omega

theorem records (u N : ℕ) : ∀ K, (∀ A<N, ∀ q, hit u A q → q≤K) → tally (spoiled u) N≤K := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro K cap
    cases N with
    | zero => simp [tally,bill]
    | succ n =>
      by_cases b : spoiled u n
      · obtain ⟨i,a,p,q,f,v,w⟩ := b
        have z := ih (i+1) (by omega) p (fun A l _ y => hitMono (by omega : A≤ i) y f)
        have e := extend (spoiled u) (i+1) (n-i)
        rw [show i+1+(n-i)=n+1 by omega] at e
        have := cap n (Nat.lt_succ_self _) q v
        omega
      · have e := ih n (by omega) K (fun A l => cap A (by omega))
        unfold tally at *;rw [bill,show bit (spoiled u n)=0 by simp [bit,b],Nat.add_zero];exact e
#print axioms clash
#print axioms records
end ExitRecord
