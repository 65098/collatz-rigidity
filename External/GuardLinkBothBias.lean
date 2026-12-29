-- Lean 4.30.0-rc2. Average odd-step excess on the right of even starts is exactly one.
import GuardLinkMergeShift
namespace GuardLinkBothBias
open Clock24 CrossScale Finset
theorem flip (x B : ℕ) :
    odds x (B+1)+odds (x+2^B) (B+1)=2*odds x B+1 := by
  have h := DeepFork.shadow x 1 B
  simp only [mul_one] at h
  obtain ⟨k,e⟩ := (show Odd (3:ℕ) from ⟨1,rfl⟩).pow (n:=odds x B)
  rw [odds,odds,h.1,h.2];omega

def mass (n b : ℕ) := ∑ i∈range (2^n),odds (2*i+b) (n+1)
theorem recur (n b : ℕ) : mass (n+1) b=2*mass n b+2^n := by
  unfold mass
  rw [pow_succ,mul_two,sum_range_add,←sum_add_distrib,mul_sum]
  have e : (∑ _i∈range (2^n),(1:ℕ))=2^n := by simp
  conv_rhs => arg 2;rw [←e]
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [show 2*(2^n+i)+b=2*i+b+2^(n+1) by rw [pow_succ];ring]
  exact flip _ _
theorem bias (n : ℕ) : mass n 0+2^n=mass n 1 := by
  induction n with
  | zero => decide
  | succ n ih => rw [recur,recur,pow_succ];omega

def pool (n : ℕ) := (range (2^n)).filter (fun i => odds (2*i) (n+1)<odds (2*i+1) (n+1))
theorem many (n : ℕ) : 2^n≤(pool n).card*(n+1) := by
  have b : mass n 1≤mass n 0+(pool n).card*(n+1) := by
    unfold mass pool
    rw [←smul_eq_mul,←sum_const,sum_filter,←sum_add_distrib]
    apply sum_le_sum
    intro i _
    have := ForestGateFiber.oddCount (2*i+1) (n+1)
    simp only [Nat.add_zero];split <;>omega
  have := bias n;omega
#print axioms many
end GuardLinkBothBias
