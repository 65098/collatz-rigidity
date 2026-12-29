-- Lean 4.19 / 4.30-rc2. GuardSwitch, GuardTwo, RiseExact.
import Proofs.GuardTwo
import RiseExact
namespace GuardSummit
open GuardSwitch GuardTwo CrossScale Clock24 FloorRoot FloorUnion StableEntry

def Strong (a n : Nat) := ∀ t≤n, ∀ y<a, y%3≠0 → ∀ i, run y i≠run a t

theorem finite {a n : Nat} (h : Strong a n) (m : Nat) (l : m≤n) : Check a m :=
  fun y b u i _ t v => h t (Nat.le_trans v l) y b u i

theorem summit {n : Nat} (o : n%2=1) (l : 3≤n) :
    ∃ a, 1<a ∧ a%3≠0 ∧ a<2^n ∧ Four a ∧ Check a a.log2 ∧ Strong a n ∧
      Hits (3^n-1) a ∧ ∀ y, y%3≠0 → Hits (3^n-1) y → a≤y := by
  have b : 8≤2^n := Nat.pow_le_pow_right (by decide : 0<2) l
  have w : 27≤3^n := Nat.pow_le_pow_right (by decide : 0<3) l
  have u : (2^n-1)%3≠0 := by
    have h (k : Nat) : (2:Nat)^(2*k+1)%3=2 := by
      rw [Nat.pow_succ,Nat.pow_mul]
      induction k with
      | zero => rfl
      | succ k ih => rw [Nat.pow_succ,Nat.mul_right_comm];omega
    have z := h (n/2)
    rw [show 2*(n/2)+1=n by omega] at z
    omega
  have p : run (2^n-1) n=3^n-1 := by
    have h := RiseClock.climb (a:=2^n-1) (k:=n) (q:=1) (by omega)
    omega
  obtain ⟨a,⟨v,⟨s,e⟩⟩,m⟩ := least (P:=fun y => y%3≠0 ∧ Hits (3^n-1) y)
    ⟨_,u,n,p⟩
  have j := m _ ⟨u,n,p⟩
  have pos : 1<a := by
    by_cases c : a=1
    · rw [c] at e;have := GuardImpostor.pair s;omega
    omega
  have d : n≤s := by
    apply Nat.le_of_not_gt
    intro f
    have h := RiseExact.ceiling a s
    rw [e,Nat.sub_add_cancel (by omega : 1≤3^n)] at h
    have z := Nat.le_trans h (Nat.mul_le_mul_left (3^s) (show a+1≤2^n by omega))
    have k : 2^(n-s)<3^(n-s) := Nat.pow_lt_pow_left (by decide) (by omega)
    have t := Nat.mul_lt_mul_of_pos_left k (show 0<3^s*2^s from
      Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))
    rw [Nat.mul_assoc,← Nat.pow_add,Nat.add_sub_of_le (by omega),
      Nat.mul_comm (3^s) (2^s),Nat.mul_assoc (2^s),← Nat.pow_add,Nat.add_sub_of_le (by omega)] at t
    exact Nat.not_lt_of_ge z t
  have g : Strong a n := by
    intro t r y h q i f
    exact Nat.not_lt_of_ge (m _ ⟨q,i+(s-t),by rw [shifted,f,← shifted,Nat.add_sub_of_le (by omega),e]⟩) h
  have al := (Nat.log2_lt (by omega : a≠0)).mpr (show a<2^n by omega)
  exact ⟨a,pos,v,by omega,band pos v (finite g 2 (by omega)),finite g _ (by omega),g,
    ⟨s,e⟩,fun y h q => m y ⟨h,q⟩⟩
#print axioms summit

def Family (a n : Nat) := 1<a ∧ a%3≠0 ∧ a<2^n ∧ Four a ∧ Check a a.log2 ∧
  Strong a n ∧ Hits (3^n-1) a ∧ ∀ y, y%3≠0 → Hits (3^n-1) y → a≤y

theorem alternative :
    (∀ B, ∃ a n, B<a ∧ n%2=1 ∧ Family a n) ∨
    (∃ a, 1<a ∧ Guard a a ∧ ∀ L, ∃ n, L<n ∧ n%2=1 ∧ Family a n) := by
  by_cases h : ∀ B, ∃ a n, B<a ∧ n%2=1 ∧ Family a n
  · exact .inl h
  right
  have t : ∃ B, ∀ L, ∃ a n, a≤B ∧ L<n ∧ n%2=1 ∧ Family a n := by
    apply Classical.byContradiction
    intro z
    apply h
    intro B
    apply Classical.byContradiction
    intro m
    apply z
    refine ⟨B,fun L => ?_⟩
    obtain ⟨a,g⟩ := summit (n:=2*L+3) (by omega) (by omega)
    exact ⟨a,_,Nat.le_of_not_gt fun b => m ⟨a,_,b,by omega,g⟩,by omega,by omega,g⟩
  obtain ⟨B,f,k⟩ := least t
  have j (L : Nat) : ∃ n, L<n ∧ n%2=1 ∧ Family B n := by
    apply Classical.byContradiction
    intro z
    have w : ∀ D, ∃ a n, a≤B-1 ∧ D<n ∧ n%2=1 ∧ Family a n := by
      intro D
      obtain ⟨a,n,b,x,y,g⟩ := f (D+L)
      have : a≠B := by intro e;subst a;exact z ⟨n,by omega,y,g⟩
      exact ⟨a,n,by omega,by omega,y,g⟩
    have := k _ w
    obtain ⟨a,n,b,_,_,g⟩ := f 0
    have := g.1;omega
  obtain ⟨n,_,_,g⟩ := j 0
  refine ⟨B,g.1,pass.mpr ?_,j⟩
  intro d
  obtain ⟨m,l,_,v⟩ := j d
  exact finite v.2.2.2.2.2.1 _ (by omega)
#print axioms alternative
end GuardSummit
