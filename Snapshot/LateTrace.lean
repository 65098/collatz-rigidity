-- Lean 4.19.0; requires SharedTrace. No arrival deadline in Late or shadows.
import SharedTrace
namespace LateTrace
open CrossScale Clock24 FloorVisits PrimitiveRoots SharedTrace MobileTail
open OddCharge WordCover Classical

def FirstRoot (a x t : Nat) := run x t=a ∧ ∀ i<t, run x i≠a

def Compact (a B D : Nat) := ∀ x≤B, ∀ t, FirstRoot a x t → t≤D

theorem finite (a B : Nat) : ∃ D, Compact a B D := by
  have one (x : Nat) : ∃ D, ∀ t, FirstRoot a x t → t≤D := by
    by_cases h : ∃ t, FirstRoot a x t
    · obtain ⟨d,e⟩ := h
      exact ⟨d,fun t p => Nat.le_of_not_gt (fun r => p.2 d r e.1)⟩
    · exact ⟨0,fun t p => False.elim (h ⟨t,p⟩)⟩
  induction B with
  | zero =>
    obtain ⟨d,h⟩ := one 0
    exact ⟨d,fun x p => by rw [show x=0 by omega];exact h⟩
  | succ B ih =>
    obtain ⟨d,h⟩ := ih
    obtain ⟨r,s⟩ := one (B+1)
    refine ⟨d+r,?_⟩
    intro x p t g
    by_cases l : x≤B
    · have := h x l t g;omega
    · subst_vars
      rw [show x=B+1 by omega] at g
      have := s t g;omega

def Late (a H m : Nat) (U : Nat → Nat) (x : Nat) :=
  ∃ t, FirstRoot a x t ∧ ∃ i≤t, H<run x i ∧ Trace m U (run x i)

theorem shadows {a B D H m x : Nat} {U : Nat → Nat} (lo : a≤B)
    (compact : Compact a B D) (cap : 2^D*B≤H) (e : Late a H m U x) :
    ∃ z s, Landing B x z s ∧ Trace m U z := by
  obtain ⟨t,p,i,l,f,r⟩ := e
  obtain ⟨s,h,g⟩ := FloorUnion.least (P:=fun s => run x s≤B) ⟨t,by simpa only [p.1] using lo⟩
  have v := g t (by simpa only [p.1] using lo)
  have before : i<s := by
    apply Nat.lt_of_not_ge
    intro u
    have root : FirstRoot a (run x s) (t-s) := by
      refine ⟨by rw [← shifted,Nat.add_sub_of_le v,p.1],?_⟩
      intro j b; rw [← shifted];exact p.2 _ (by omega)
    have d := compact _ h _ root
    have q := MobileTail.rise (run x s) (i-s)
    rw [← shifted,Nat.add_sub_of_le u] at q
    have k := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0<2) (show i-s≤D by omega)) h
    exact Nat.not_lt_of_ge (Nat.le_trans q (Nat.le_trans k cap)) f
  obtain ⟨j,w,k,b⟩ := r
  exact ⟨run x s,s,⟨rfl,h,fun j u => Nat.lt_of_not_ge (fun o => Nat.not_le_of_gt u (g j o))⟩,
    j,w,k+(s-i),by rw [shifted,b,← shifted,Nat.add_sub_of_le (by omega)]⟩

-- No deadline for the actual meeting, only an error term for slow first descent.
theorem budget (a B D H n N W l k m : Nat) (U : Nat → Nat)
    (lo : a≤B) (compact : Compact a B D) (cap : 2^D*B≤H)
    (c : 2*n≤B) (size : n*(2*N)<B*W) (level : B<2^l) (depth : 9*k≤l) :
    20^k*tally (fun i => Late a H m U (N+i)) N ≤
    2*W*(n+1)*(22*(19^k*2^l)+20^k*(9*k*m)) +
      20^k*tally (fun i => ∀ t≤n, B<run (N+i) t) N := by
  have u : tally (fun i => Late a H m U (N+i)) N ≤
      tally (Captured B n N m U) N + tally (fun i => ∀ t≤n, B<run (N+i) t) N := by
    unfold tally;rw [← TripleAverage.add];apply HubVariance.mono
    intro i _
    by_cases h : Late a H m U (N+i)
    · rw [bit,if_pos h]
      obtain ⟨z,t,p,g⟩ := shadows lo compact cap h
      by_cases s : t≤n
      · have f := (projection B n N m U i).mpr ⟨z,⟨t,s,p⟩,g⟩
        simp [bit,f]
      · have e : ∀ t≤n, B<run (N+i) t := fun j b => p.2.2 j (by omega)
        unfold bit;rw [if_pos e];omega
    · simp [bit,h]
  have q := Nat.mul_le_mul_left (20^k) u
  rw [Nat.mul_add] at q
  exact Nat.le_trans q (Nat.add_le_add (SharedTrace.total _ _ _ _ _ _ _ _ c size level depth) (Nat.le_refl _))
#print axioms finite
#print axioms shadows
#print axioms budget
end LateTrace
