import ShellPull
import RecordCandidate

/-! Convert a near-critical odd-block barrier to the shorter of the
complete shell clock and the entrance clock. -/
namespace ShellSlope
open Finset CrossScale Clock24 RecordEncode ShellPull Q1Retention
variable {x z r L h : ℕ}

def width (L h : ℕ) := 2^((h+L-1)/L)

theorem reserve (l : 0<L) (h : ℕ) : 2^h ≤ (width L h)^L := by
  unfold width
  rw [←pow_mul,Nat.mul_comm]
  have q := Nat.div_add_mod (h+L-1) L
  have t := Nat.mod_lt (h+L-1) l
  exact Nat.pow_le_pow_right (by decide) (by omega)

def fast (L : ℕ) (w : List ℕ) : Prop :=
  ∀ j ≤ w.length, (2^(w.reverse.take j).sum)^L ≤ (3^j)^L * 2^j

theorem bounded (l : 0<L) (o : z%2=1) (f : fast L (word z r))
    {t : ℕ} (u : t ≤ h) (p : t ≤ (word z r).sum) :
    2^t ≤ width L h * 3^odds z t := by
  obtain ⟨b,d⟩ := RecordCandidate.incomplete (path o r) t (by rwa [List.sum_reverse])
  rw [List.length_reverse] at b
  apply le_of_pow_le_pow_left₀ l.ne' (Nat.zero_le _)
  rw [mul_comm (width ..),mul_pow]
  exact (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) d) L).trans
    ((f _ b).trans (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_right (by decide)
      ((RecordShort.length z t).trans u)).trans (reserve l h))))

#print axioms reserve
#print axioms bounded
end ShellSlope

