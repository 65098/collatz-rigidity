import HeightGain
namespace ExitSieve
open CrossScale HeightGain OddCharge
theorem step (H x : Nat) (h : 2 ≤ H) :
    Safe H x ↔ x ≤ H ∧ Safe H (T x) := by
  constructor
  · intro s
    refine ⟨?_,front _ _ h s⟩
    obtain ⟨j,_,p⟩ := s
    exact p 0 (by omega)
  · exact fun a => back _ _ a.1 a.2

-- The three words meet at the same shortcut time and odd count.
theorem fork (u H : Nat) (h : 2 ≤ H) :
    (Safe H (32*u+4) ↔ 32*u+4 ≤ H ∧ Safe H (12*u+2)) ∧
    (Safe H (32*u+5) ↔ 48*u+8 ≤ H ∧ Safe H (12*u+2)) ∧
    (Safe H (32*u+6) ↔ 36*u+8 ≤ H ∧ Safe H (12*u+2)) := by
  have a : T (32*u+4) = 16*u+2 := by unfold T; split <;> omega
  have b : T (16*u+2) = 8*u+1 := by unfold T; split <;> omega
  have c : T (8*u+1) = 12*u+2 := by unfold T; split <;> omega
  have d : T (32*u+5) = 48*u+8 := by unfold T; split <;> omega
  have e : T (48*u+8) = 24*u+4 := by unfold T; split <;> omega
  have f : T (24*u+4) = 12*u+2 := by unfold T; split <;> omega
  have g : T (32*u+6) = 16*u+3 := by unfold T; split <;> omega
  have i : T (16*u+3) = 24*u+5 := by unfold T; split <;> omega
  have j : T (24*u+5) = 36*u+8 := by unfold T; split <;> omega
  have k : T (36*u+8) = 18*u+4 := by unfold T; split <;> omega
  have l : T (18*u+4) = 9*u+2 := by unfold T; split <;> omega
  have n : T (12*u+2) = 6*u+1 := by unfold T; split <;> omega
  have o : T (6*u+1) = 9*u+2 := by unfold T; split <;> omega
  rw [step H (32*u+4) h,a,step H (16*u+2) h,b,step H (8*u+1) h,c,
      step H (32*u+5) h,d,step H (48*u+8) h,e,step H (24*u+4) h,f,
      step H (32*u+6) h,g,step H (16*u+3) h,i,step H (24*u+5) h,j,
      step H (36*u+8) h,k,step H (18*u+4) h,l,step H (12*u+2) h,n,
      step H (6*u+1) h,o]
  by_cases p : Safe H (9*u+2) <;> simp [p] <;> omega

theorem bands (m u : Nat) (lo : 8*m ≤ u) (hi : u < 9*m) :
    144*m ≤ 32*u+4 ∧ 32*u+6 < 288*m ∧
    T (32*u+6) ≤ 288*m ∧ 288*m < T (32*u+5) ∧
    ¬ Safe (288*m) (32*u+6) ∧ ¬ Safe (324*m) (32*u+5) ∧
    (Safe (288*m) (32*u+4) →
      Safe (324*m) (32*u+6) ∧ Safe (432*m) (32*u+5)) := by
  have a := fork u (288*m) (by omega)
  have b := fork u (324*m) (by omega)
  have c := fork u (432*m) (by omega)
  refine ⟨by omega,by omega,by unfold T;split <;> omega,by unfold T;split <;> omega,
    fun p => ?_,fun p => ?_,fun p => ?_⟩
  · have := (a.2.2.mp p).1
    omega
  · have := (b.2.1.mp p).1
    omega
  · have q := (a.1.mp p).2
    exact ⟨b.2.2.mpr ⟨by omega,monoHeight (by omega) q⟩,
      c.2.1.mpr ⟨by omega,monoHeight (by omega) q⟩⟩

-- 0/1 inputs. exit is a short prefix exit, gain counts only surviving rows.
theorem sieve (n : Nat) (bad exit old gain : Nat → Nat)
    (unit : ∀ i<n, bad i ≤ 1 ∧ exit i ≤ 1 ∧ gain i ≤ 1)
    (lost : ∀ i<n, bad i=1 ∨ exit i=1 ∨ gain i=1 → 1 ≤ old i)
    (fresh : ∀ i<n, gain i=1 → bad i=0 ∧ exit i=0) :
    bill bad n + bill exit n + bill gain n ≤
      bill old n + bill (fun i => bad i * exit i) n := by
  induction n with
  | zero => simp [bill]
  | succ n ih =>
    have q := ih (fun i h => unit i (by omega)) (fun i h => lost i (by omega))
      (fun i h => fresh i (by omega))
    have u := unit n (by omega)
    have l := lost n (by omega)
    have f := fresh n (by omega)
    simp only [bill]
    rcases (show bad n=0 ∨ bad n=1 by omega) with e|e <;> simp [e] <;> omega

theorem ratio (n b e g d joint err : Nat)
    (cut : b+e+g ≤ d+joint) (mix : n*joint ≤ b*e+err) :
    b*(n-e) + n*(e+g) ≤ n*d+err ∨ n<e := by
  by_cases p : n<e
  · exact Or.inr p
  left
  have t := Nat.mul_le_mul_left n cut
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_add] at t
  rw [Nat.mul_sub,Nat.mul_add,Nat.mul_comm b n]
  have := Nat.mul_le_mul_left b (show e≤n by omega)
  rw [Nat.mul_comm b n] at this
  omega
#print axioms bands
#print axioms sieve
#print axioms ratio
end ExitSieve
