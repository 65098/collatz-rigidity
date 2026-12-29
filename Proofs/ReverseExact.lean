import Proofs.ReverseSieve
import Proofs.ClockResidue

namespace ReverseSieve
open Clock24 CrossScale OddCharge

def Expanding (a d : Nat) := ∃ y, y%3≠0 ∧ run y d=a ∧ 2^d < 3^odds y d

/-- Every expanding unit ancestor, however large, reduces to a finite
residue certificate at the very same depth. -/
theorem exactDepth (a d : Nat) :
    Expanding a d ↔ ∃ r, Valid r ∧ r.depth=d ∧ a%modulus r=r.residue := by
  constructor
  · rintro ⟨y,u,e,h⟩
    let x := y%(2^d*3)
    have unit : x%3≠0 := by
      unfold x
      rw [Nat.mod_mod_of_dvd y (show 3 ∣ 2^d*3 from ⟨2^d,Nat.mul_comm _ _⟩)]
      exact u
    obtain ⟨s,p,_⟩ := ClockResidue.reduce y d 3 (by decide)
    change odds x d=odds y d at s
    change run x d=_ at p
    rw [e] at p
    have g := Nat.mul_lt_mul_of_pos_right h (show 0<x by omega)
    have o := ordered x d
    unfold base top at o
    rw [s] at o
    have v : x<run x d := Nat.lt_of_mul_lt_mul_left (Nat.lt_of_lt_of_le g o)
    refine ⟨⟨x,d,run x d,odds y d⟩,?_,rfl,?_⟩
    · refine ⟨unit,v,?_,?_,rfl,s⟩
      · simp only [modulus,Nat.pow_succ,p]
        exact Nat.mod_lt _ (Nat.mul_pos (Nat.pow_pos (by decide)) (by decide))
      · simp only [modulus,stride,Nat.pow_succ]
        exact Nat.mul_lt_mul_of_pos_right h (by decide)
    · simp only [modulus,Nat.pow_succ,p]
  · rintro ⟨r,p,rfl,e⟩
    let n := a/modulus r
    obtain ⟨w,t⟩ := lift r p n
    rw [←e] at w
    unfold n at w
    rw [Nat.mod_add_div] at w
    refine ⟨_,t,w,?_⟩
    unfold stride
    rw [(ClockResidue.shiftBlock r.src r.depth 3 n).1,p.2.2.2.2.2]
    have g := p.2.2.2.1
    unfold modulus stride at g
    rw [Nat.pow_succ] at g
    exact Nat.lt_of_mul_lt_mul_right g

theorem noExpansion {a : Nat} (g : FloorRoot.Minimum a) (d : Nat) : ¬Expanding a d := by
  intro e
  obtain ⟨r,p,_,h⟩ := (exactDepth _ _).mp e
  exact exclude g r p h

/-- Every suffix ending at the least ternary-unit counterexample must be
nonexpanding, including a suffix which crosses a repeated state. -/
theorem suffix {a y n : Nat} (g : FloorRoot.Minimum a) (u : y%3≠0)
    (e : run y n=a) (j : Nat) (p : j≤n) :
    3^odds y n ≤ 3^odds y j * 2^(n-j) := by
  have h : run (run y j) (n-j)=a := by
    rw [← shifted,Nat.add_sub_of_le p,e]
  have b : 3^odds (run y j) (n-j) ≤ 2^(n-j) := by
    apply Nat.le_of_not_gt
    intro r
    exact noExpansion g _ ⟨_,GateTest.unit y j u,h,r⟩
  have k := ChargeLanding.splitOdds y j (n-j)
  rw [Nat.add_sub_of_le p] at k
  rw [k,Nat.pow_add]
  exact Nat.mul_le_mul_left _ b

end ReverseSieve
