import ProgressionCuts

/- Arithmetic bridge between cuts 2B and B, and the anchored finite-cut test.
   All probability and entropy arguments are separate. -/
namespace BandPair
open ProgressionCuts

def T (n : Nat) := if n%2=0 then n/2 else (3*n+1)/2
def arm (b : Nat) := (4*b-1)/3
def Good (B b : Nat) :=
  16 ≤ B ∧ 7*B < 8*b ∧ b ≤ B ∧ (b%9=1 ∨ b%9=4)

theorem arms {B b : Nat} (h : Good B b) :
    B < arm b ∧ arm b ≤ 2*B ∧ arm b < 2*b ∧ B < 2*b ∧ 2*b ≤ 2*B ∧
    arm b % 3 ≠ 0 ∧ (2*b)%3 ≠ 0 ∧ arm b % 2=1 ∧
    T (arm b)=2*b ∧ T (2*b)=b := by
  unfold Good at h
  unfold T arm
  split <;> split <;> omega

def Lands (B x b : Nat) := ∃ i, First T B x i ∧ run T x i = b

theorem bridge {B b x y : Nat} (g : Good B b)
    (hx : Lands (2*B) x (arm b)) (hy : Lands (2*B) y (2*b)) :
    Meets T x y ∧ Lands B x b ∧ Lands B y b := by
  obtain ⟨i,fi,ri⟩ := hx
  obtain ⟨j,fj,rj⟩ := hy
  obtain ⟨a,_,_,d,_,_,_,_,p,q⟩ := arms g
  have l : run T x (i+1) = 2*b := by rw [run,ri,p]
  have e : run T x (i+1+1) = b := by rw [run,l,q]
  have f : run T y (j+1) = b := by rw [run,rj,q]
  have le := g.2.2.1
  refine ⟨⟨i+1,j,l.trans rj.symm⟩,
      ⟨i+1+1,⟨by rw [e];exact le,?_⟩,e⟩,
      ⟨j+1,⟨by rw [f];exact le,?_⟩,f⟩⟩
  · intro t h
    by_cases r : t<i
    · have := fi.2 t r
      omega
    rcases (show t=i ∨ t=i+1 by omega) with u|u
    · rw [u,ri];exact a
    · rw [u,l];exact d
  · intro t h
    by_cases r : t<j
    · have := fj.2 t r
      omega
    rw [show t=j by omega,rj];exact d

theorem project {B D x y b u v : Nat} (d : D ≤ B)
    (hx : Lands B x b) (hy : Lands B y b)
    (px : Lands D x u) (py : Lands D y v) : u = v := by
  obtain ⟨i,fi,ri⟩ := hx
  obtain ⟨j,fj,rj⟩ := hy
  obtain ⟨s,fs,rs⟩ := px
  obtain ⟨t,ft,rt⟩ := py
  have is : i ≤ s := by
    apply Nat.le_of_not_gt
    intro h
    have := fi.2 s (by omega)
    have := fs.1
    omega
  have jt : j ≤ t := by
    apply Nat.le_of_not_gt
    intro h
    have := fj.2 t (by omega)
    have := ft.1
    omega
  have f := afterPrefix T fs is
  have g := afterPrefix T ft jt
  rw [ri] at f
  rw [rj] at g
  have eq := unique T f g
  calc
    u = run T b (s-i) := by rw [← ri,← append,Nat.add_sub_of_le is,rs]
    _ = run T b (t-j) := by rw [eq]
    _ = v := by rw [← rj,← append,Nat.add_sub_of_le jt,rt]

theorem noReuse {B D b c x y : Nat} (d : 2*D ≤ B)
    (g : Good B b) (h : Good D c)
    (hx : Lands (2*B) x (arm b)) (hy : Lands (2*B) y (2*b))
    (px : Lands (2*D) x (arm c)) (py : Lands (2*D) y (2*c)) : False := by
  obtain ⟨_,u,v⟩ := bridge g hx hy
  exact Nat.ne_of_lt (arms h).2.2.1 (project d u v px py)

-- An approximation which keeps an anchored difference needs a genuinely
-- disconnected low vertex, even if the approximations are allowed to vary.
def InvTo (H : Nat) (f : Nat → Nat) :=
  ∀ n, 0 < n → n ≤ H → f (T n) = f n

theorem through {x : Nat} (p : 0 < x) (i : Nat) :
    ∃ H, ∀ h ≥ H, ∀ f, InvTo h f → f (run T x i) = f x ∧ 0 < run T x i := by
  induction i with
  | zero => exact ⟨0,fun _ _ _ _ => ⟨rfl,p⟩⟩
  | succ i ih =>
    obtain ⟨H,e⟩ := ih
    refine ⟨max H (run T x i),?_⟩
    intro h ge f a
    obtain ⟨q,l⟩ := e h (by omega) f a
    rw [run,a _ l (by omega),q]
    have pos (n : Nat) (hn : 0<n) : 0<T n := by unfold T;split <;> omega
    exact ⟨rfl,pos _ l⟩

theorem connectedPrefix (R : Nat) (c : ∀ n, 0 < n → n ≤ R → Meets T n 1) :
    ∃ H, ∀ h ≥ H, ∀ f, InvTo h f → ∀ n, 0 < n → n ≤ R → f n = f 1 := by
  induction R with
  | zero => exact ⟨0,fun _ _ _ _ n p r => by omega⟩
  | succ R ih =>
    obtain ⟨H,a⟩ := ih (fun n p r => c n p (by omega))
    obtain ⟨i,j,e⟩ := c (R+1) (by omega) (by omega)
    obtain ⟨I,u⟩ := through (x:=R+1) (by omega) i
    obtain ⟨J,v⟩ := through (x:=1) (by decide) j
    refine ⟨H+I+J,?_⟩
    intro h q f g n p r
    by_cases t : n ≤ R
    · exact a h (by omega) f g n p t
    have w := (u h (by omega) f g).1
    rw [e,(v h (by omega) f g).1] at w
    rw [show n = R+1 by omega,w]

#print axioms bridge
#print axioms noReuse
#print axioms connectedPrefix
end BandPair
