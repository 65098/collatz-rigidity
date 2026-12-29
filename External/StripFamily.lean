-- Lean 4.30.0-rc2. Large arithmetic families, not necessarily consecutive.
import StripFiber
namespace StripFamily
open StripFiber StripLines StripClock IslandLadderLog GuardClockReuse
open ScaleMatching ScaleFloor GateTest StripMesh GuardClockBands GuardClockMeshCut
noncomputable section

def debit (h : ℕ) := span h+1+7*(h.log2+1)

theorem size {h n m : ℕ} (l : Fits h n)
    (a : 1/((h:ℝ)+1)^2 < charge h n m) :
    2^n < (6*step h+2)*span h*2*(h+1)^2*m := by
  have p := l.2.2
  have g : 1≤step h := Nat.mul_pos (by decide : 0<32768) (Nat.succ_pos _)
  have v : 1≤(h-n).sqrt := Nat.sqrt_le_sqrt (by omega : 1≤h-n)
  have w : (1:ℝ)≤(h-n).sqrt := by exact_mod_cast v
  have q : (0:ℝ)<(h-n).sqrt := by linarith
  unfold charge at a
  field_simp at a
  have u : (2:ℝ)^n < (6*step h+2:ℝ)*span h*2*(h+1:ℝ)^2*m := by
    linarith only [a,mul_le_mul_of_nonneg_left w (by positivity : (0:ℝ)≤2^n)]
  exact_mod_cast u

private theorem arith {j s L v w n u t : ℕ}
    (a : 2^n< v*u) (b : u≤L*w) (d : w≤2^(s+1)*t) (z : v*L≤2^(7*j)) :
    2^n < 2^(s+1+7*j)*t := by
  have x := a.trans_le (Nat.mul_le_mul_left v (b.trans (Nat.mul_le_mul_left L d)))
  rw [← mul_assoc v L] at x
  apply x.trans_le
  rw [add_comm (s+1) (7*j),pow_add 2 (7*j) (s+1),mul_assoc (2^(7*j))]
  exact Nat.mul_le_mul_right _ z

set_option maxHeartbeats 320000 in
theorem large {h n : ℕ} {M : Finset (ℕ × ℕ)}
    (l : 2^128≤h) (p : Fits h n) (m : Matching h n M)
    (v : 1/((h:ℝ)+1)^2 < charge h n M.card) :
    ∃ T ⊆ M, Pencil h n T ∧ 2^n < 2^(debit h)*T.card := by
  have b := size p v
  obtain ⟨S,g,s,q⟩ := select p m
  have j : S.Nonempty := Finset.card_pos.mp (by
    by_contra! e;rw [show S.card=0 by omega,mul_zero] at q
    rw [show M.card=0 by omega,mul_zero] at b;exact Nat.not_lt_zero _ b)
  obtain ⟨T,f,t,r⟩ := extract p j s
  have c := StripSpan.small l
  have z : lossFactor h ≤ (h+1)^2 := by
    unfold lossFactor;rw [pow_two];apply Nat.mul_le_mul <;> omega
  have w : (6*step h+2)*span h*2*(h+1)^2*lossFactor h ≤ 2^(7*(h.log2+1)) := by
    have x := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (by omega : 6*step h+2≤h+1) (by omega : span h≤h+1))
        (by omega : 2≤h+1)) (le_refl ((h+1)^2))
    apply (Nat.mul_le_mul x z).trans
    rw [show (h+1)*(h+1)*(h+1)*(h+1)^2*(h+1)^2=(h+1)^7 by ring,
      mul_comm 7,pow_mul]
    exact Nat.pow_le_pow_left (Nat.lt_log2_self (n:=h)) 7
  exact ⟨T,f.trans g,t,arith b q r w⟩

theorem halfSize {h : ℕ} (l : 2^128≤h) : debit h+h/3≤h/2 := by
  have a := StripSpan.small l
  unfold step at a
  unfold debit
  omega

theorem forced (bad : ∃ x, 0<x ∧ ¬Converges x) :
    ∃ δ : ℝ, 0<δ ∧ ∃ K : ℕ, ∀ k≥K, Good k → ∃ S : Finset ℕ, S⊆zone k ∧
      δ≤costOf S ∧ δ*k.sqrt≤S.card ∧ ∀ h∈S,
      (∀ n, Fits h n → ∃ T, Pencil h n T ∧ 2^n<2^(debit h)*T.card) ∧
      ∃ T, Pencil h (h/2) T ∧ 2^(h/3)<T.card := by
  obtain ⟨δ,p,w⟩ := ScaleFloor.forced bad
  have paid : Summable (fun h : ℕ => 1/((h:ℝ)+1)^2) := by
    simpa using (summable_nat_add_iff 1).mpr
      (Real.summable_one_div_nat_pow.mpr (by decide : 1<(2:ℕ)))
  obtain ⟨K,j⟩ := w _ (fun _ => by positivity) paid
  refine ⟨δ,p,K+2^128,fun k b m => ?_⟩
  obtain ⟨S,q,e,u,f⟩ := j k (by omega) m
  refine ⟨S,q,e,u,fun h l => ?_⟩
  have x := (Finset.mem_Ico.mp (q l)).1
  have c : 2^128≤h := by omega
  have g (n : ℕ) (t : Fits h n) : ∃ T, Pencil h n T ∧ 2^n<2^(debit h)*T.card := by
    obtain ⟨M,r,o⟩ := (f h l).2 n t
    obtain ⟨T,_,a,v⟩ := large c t r o
    exact ⟨T,a,v⟩
  obtain ⟨T,y,z⟩ := g _ (StripSpan.half c).1
  refine ⟨g,T,y,Nat.lt_of_mul_lt_mul_left (a:=2^debit h) ?_⟩
  rw [← pow_add]
  exact (Nat.pow_le_pow_right (by decide : 0<2) (halfSize c)).trans_lt z

#print axioms large
#print axioms forced
end
end StripFamily
