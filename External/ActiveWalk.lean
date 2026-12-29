-- Lean 4.30.0-rc2, Mathlib. Deterministic tree of relative affine states.
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Positivity
namespace ActiveWalk
abbrev S := ℕ × ℤ
def L (a : S) : S :=
  if a.2%2=0 then (a.1,a.2/2) else (a.1+1,(3*a.2+1)/2)
def R (a : S) : S :=
  if a.2%2=0 then (a.1,(3*a.2+1-3^a.1)/2)
  else if a.1=0 then (1,(1-3*a.2)/2) else (a.1-1,(a.2-3^(a.1-1))/2)
noncomputable def mean (f : S → ℝ) (a : S) := (f (L a)+f (R a))/2
def dead : S := (0,0)
noncomputable def live (a : S) : ℝ := if a=dead then 0 else 1
noncomputable def survive : ℕ → S → ℝ
| 0 => live
| n+1 => mean (survive n)
theorem killed (n : ℕ) : survive n dead=0 := by
  induction n with
  | zero => simp [survive,live]
  | succ n ih => rw [survive,mean,show L dead=dead by decide,show R dead=dead by decide,ih];norm_num
theorem bounded (n : ℕ) (a : S) : 0≤survive n a ∧ survive n a≤1 := by
  induction n generalizing a with
  | zero => simp only [survive,live];split <;> norm_num
  | succ n ih =>
    rw [survive,mean]
    obtain ⟨u,v⟩ := ih (L a)
    obtain ⟨x,y⟩ := ih (R a)
    constructor <;> linarith
def Good (a : S) := ∃ n, survive n a < 1
theorem pull {a : S} (p : Good (L a) ∨ Good (R a)) : Good a := by
  rcases p with ⟨n,h⟩|⟨n,h⟩
  · refine ⟨n+1,?_⟩
    rw [survive,mean];linarith [(bounded n (R a)).2]
  · refine ⟨n+1,?_⟩
    rw [survive,mean];linarith [(bounded n (L a)).2]

theorem absorb (c : ℤ) : Good (0,c) := by
  induction c using WellFounded.induction (measure (fun c : ℤ => c.natAbs)).wf with
  | h c ih =>
    have recu (d : ℤ) (p : d.natAbs<c.natAbs) : Good (0,d) := ih d p
    by_cases e : c=0
    · subst c;exact ⟨0,by rw [show (0,(0:ℤ))=dead from rfl,killed];norm_num⟩
    by_cases z : c%2=0
    · apply pull;left
      simp only [L,z,if_true];apply recu;omega
    have g : Good (1,2) := by
      apply pull;left;apply pull;right
      exact ⟨0,by rw [show R (L (1,2))=dead by decide,killed];norm_num⟩
    by_cases b : c=1
    · subst c;apply pull;left;exact g
    by_cases y : c= -1
    · subst c;apply pull;right;exact g
    by_cases w : c%4=3
    · apply pull;left;apply pull;right
      simp only [L,R,z,if_false,show (3*c+1)/2%2≠0 by omega, Nat.zero_add, Nat.one_ne_zero,
        Nat.sub_self, pow_zero]
      apply recu;omega
    · apply pull;right;apply pull;right
      simp only [R,z,if_false,if_true,show (1-3*c)/2%2≠0 by omega, Nat.one_ne_zero,
        Nat.sub_self, pow_zero]
      apply recu;omega
noncomputable def fund : ℕ → S → ℝ
| 0 => fun _ => 0
| n+1 => fun a => fund n a + survive n a
theorem credit (n : ℕ) (a : S) :
    0 ≤ fund n a ∧ fund n a - mean (fund n) a = live a - survive n a := by
  induction n with
  | zero => simp [fund,mean,survive]
  | succ n ih =>
    constructor
    · exact add_nonneg ih.1 (bounded n a).1
    · simp only [fund,mean,survive]
      unfold mean at ih;linarith [ih.2]

def Bank (f : S → ℝ) := ∀ a, 0≤ f a ∧ mean f a ≤ f a
theorem bankAdd {f g : S → ℝ} (h : Bank f) (k : Bank g) : Bank (fun a => f a + g a) := by
  intro a
  constructor
  · exact add_nonneg (h a).1 (k a).1
  · have u := (h a).2;have v := (k a).2
    unfold mean at *;linarith
theorem deposit (d : ℤ) :
    ∃ f, Bank f ∧ (d≠0 → mean f (0,d)+1≤f (0,d)) := by
  obtain ⟨n,w⟩ := absorb d
  let b := (1-survive n (0,d))⁻¹
  have e : 0<b := inv_pos.mpr (by linarith)
  have scaled (a) : mean (fun x => b*fund n x) a=b*mean (fund n) a := by unfold mean;ring
  refine ⟨fun x => b*fund n x,?_,?_⟩
  · intro a
    refine ⟨mul_nonneg e.le (credit n a).1,?_⟩
    rw [scaled]
    apply mul_le_mul_of_nonneg_left _ e.le
    have u := (credit n a).2
    by_cases p : a=dead
    · subst a;rw [killed,live,if_pos rfl] at u;linarith
    · rw [live,if_neg p] at u;linarith [(bounded n a).2]
  · intro p;rw [scaled]
    have u := (credit n (0,d)).2
    rw [live,if_neg (show ((0,d):S)≠dead by simp [dead,p])] at u
    have v : b*(fund n (0,d)-mean (fund n) (0,d))=1 := by
      rw [u];exact inv_mul_cancel₀ (by linarith)
    linarith

theorem reserve (N : ℕ) :
    ∃ f, Bank f ∧ ∀ d : ℤ, d≠0 → d.natAbs≤N → mean f (0,d)+1≤f (0,d) := by
  induction N with
  | zero => exact ⟨fun _ => 0,by intro a;simp [mean],by intros;omega⟩
  | succ N ih =>
    obtain ⟨f,h,g⟩ := ih
    obtain ⟨u,j,v⟩ := deposit (N+1)
    obtain ⟨w,k,z⟩ := deposit (-(N+1))
    refine ⟨_,bankAdd (bankAdd h j) k,?_⟩
    intro d p q
    have a := (h (0,d)).2;have b := (j (0,d)).2;have c := (k (0,d)).2
    have t : mean f (0,d)+1≤f (0,d) ∨ mean u (0,d)+1≤u (0,d) ∨ mean w (0,d)+1≤w (0,d) := by
      rcases (show d.natAbs≤N ∨ d=N+1 ∨ d= -(N+1) by omega) with r|r|r
      · exact Or.inl (g d p r)
      · subst d;exact Or.inr (Or.inl (v p))
      · subst d;exact Or.inr (Or.inr (z p))
    unfold mean at *
    rcases t with t|t|t <;> linarith
#print axioms reserve
end ActiveWalk
