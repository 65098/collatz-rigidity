-- Lean 4.30.0-rc2. Realisation along actual binary lifts of a front.
import GuardRankRoute
namespace GuardRankReal
open GuardRankRoute GuardRankFuel ActiveWalk SummitTree

theorem digit {a b : Arm} {s : S} (p : MatchState a b s) (d : ℕ) :
    MatchState (step a d) (step b d) (L s) ∨ MatchState (step a d) (step b d) (R s) := by
  rcases p with p|p
  · have e := advance p d
    split at e
    · exact .inl e
    · exact .inr e
  have e := advance p d
  split at e
  · exact .inl (Or.symm e)
  exact .inr (Or.symm e)

theorem chooseDigit {a b : Arm} {s : S} (p : MatchState a b s) (f : S → S)
    (l : f=L ∨ f=R) : ∃ d<2, MatchState (step a d) (step b d) (f s) := by
  have g {u v : Arm} (w : Rep u v s) : ∃ d<2, MatchState (step u d) (step v d) (f s) := by
    have z := advance w 0
    have t := advance w 1
    have e := flip u
    rcases l with rfl|rfl
    · by_cases q : val u 0%2=0
      · rw [if_pos q] at z;exact ⟨0,by decide,z⟩
      rw [if_pos (by omega)] at t;exact ⟨1,by decide,t⟩
    by_cases q : val u 0%2=0
    · rw [if_neg (e.mp q)] at t;exact ⟨1,by decide,t⟩
    rw [if_neg q] at z;exact ⟨0,by decide,z⟩
  rcases p with p|p
  · exact g p
  obtain ⟨d,j,v⟩ := g p
  exact ⟨d,j,Or.symm v⟩

theorem realise {a b : Arm} {s : S} {n : ℕ} (p : MatchState a b s) (f : Route n s) :
    ∃ i<2^n, ¬miss a b n i := by
  induction f generalizing a b with
  | @done n =>
    have w {x y : Arm} (g : Rep x y dead) : x=y := by
      cases x;cases y;simp [Rep,dead] at g;congr <;> omega
    have e : a=b := p.elim w (fun l => (w l).symm)
    exact ⟨0,Nat.two_pow_pos _,by simp [miss,e]⟩
  | @left n s _ ih =>
    obtain ⟨d,l,w⟩ := chooseDigit p L (.inl rfl)
    obtain ⟨i,u,g⟩ := ih w
    exact ⟨2*i+d,by rw [pow_succ];omega,mt (branch a b n i d).mp g⟩
  | @right n s _ ih =>
    obtain ⟨d,l,w⟩ := chooseDigit p R (.inr rfl)
    obtain ⟨i,u,g⟩ := ih w
    exact ⟨2*i+d,by rw [pow_succ];omega,mt (branch a b n i d).mp g⟩

def small (m : ℕ) (s : S) := s.1≤m ∧ -(4:ℤ)^m≤s.2 ∧ s.2≤4^m

theorem stay {s : S} {m : ℕ} (p : small m s) : small (m+1) (L s) ∧ small (m+1) (R s) := by
  have e : (3:ℤ)^s.1≤4^m :=
    (pow_le_pow_right₀ (by decide : (1:ℤ)≤3) p.1).trans (pow_le_pow_left₀ (by decide) (by decide) _)
  have f := pow_le_pow_right₀ (by decide : (1:ℤ)≤3) (show s.1-1≤s.1 by omega)
  have g : 0<(3:ℤ)^(s.1-1) := by positivity
  unfold small at *
  rw [pow_succ]
  unfold L R
  split_ifs <;> simp only <;> omega

def limit (m : ℕ) := 77*m+4
theorem close {m : ℕ} {s : S} (p : small m s) : Route (limit m) s := by
  obtain ⟨h,c⟩ := s
  change h≤m ∧ -(4:ℤ)^m≤c ∧ c≤4^m at p
  have b : charge h c≤5*m := by
    unfold charge
    cases h with
    | zero => have := cap 0 c;have := GuardRankFuel.bound 0;simp only [Nat.zero_sub];omega
    | succ n => have := bank n c;have := GuardRankFuel.bound (n+1);simp only [Nat.add_sub_cancel];omega
  have x : (3:ℤ)^h≤2^(2*m) := by
    rw [pow_mul]
    exact (pow_le_pow_right₀ (by decide : (1:ℤ)≤3) p.1).trans (pow_le_pow_left₀ (by decide) (by decide) _)
  have z : (c.natAbs:ℤ)≤2^(2*m) := by rw [pow_mul];norm_num;exact abs_le.mpr p.2
  exact pad (down _ _ _ _ b x (by exact_mod_cast z)) (by unfold limit;omega)

theorem front {m k x : ℕ} {a b : Arm} {s : S} (u : x<2^m) (p : MatchState a b s)
    (z : small k s) :
    ∃ r<2^(limit (k+m)), ¬miss a b (limit (k+m)+m) (x+2^m*r) := by
  induction m generalizing k x a b s with
  | zero =>
    have e : x=0 := by rw [pow_zero] at u;omega
    simpa [e] using realise p (close z)
  | succ m ih =>
    have l : x/2<2^m := by rw [pow_succ] at u;omega
    have t : ∃ v, MatchState (step a (x%2)) (step b (x%2)) v ∧ small (k+1) v := by
      rcases digit p (x%2) with e|e
      · exact ⟨_,e,(stay z).1⟩
      exact ⟨_,e,(stay z).2⟩
    obtain ⟨v,g,f⟩ := t
    obtain ⟨r,h,j⟩ := ih l g f
    rw [show k+(m+1)=k+1+m by omega,← add_assoc]
    refine ⟨r,h,?_⟩
    rw [show x+2^(m+1)*r=2*(x/2+2^m*r)+x%2 by rw [pow_succ',mul_assoc,mul_add];omega]
    exact mt (branch _ _ _ _ _).mp j
#print axioms realise
#print axioms front
end GuardRankReal
