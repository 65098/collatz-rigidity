import EffectiveClear
import FloorRoot

namespace LateBasin
open CrossScale Clock24 EffectiveScale SharedShell PrimitiveRoots FloorRoot WordCover Classical

def Good (b z d M : Nat) (U : Nat → Nat) (i : Nat) :=
  Hits b (2^d+i) ∧ LongClear d (2^d+i) M U ∧ ∀ s, run (2^d+i) s=z → 3*d<s

/-- The last free anchor excludes the entire orbit of z through time 3*d. -/
theorem retain (b z C d M : Nat) (U : Nat → Nat)
    (big : 11200000≤d) (c : C≤d) (space : M<d)
    (pos : 2^d<2*C*shell (Hits b) d) :
    2^d<4*C*tally (Good b z d M U) (2^d) := by
  let V := fun a => if a=M then z else U a
  have h := manyClear (Hits b) C d (M+1) V big c space pos
  apply Nat.lt_of_lt_of_le h
  apply Nat.mul_le_mul_left
  unfold tally
  apply HubVariance.mono
  intro i _
  by_cases p : Hits b (2^d+i) ∧ LongClear d (2^d+i) (M+1) V
  · have g : Good b z d M U i := by
      refine ⟨p.1,⟨?_,p.2.2⟩,?_⟩
      · rintro s hs ⟨a,ha,t,e⟩
        exact p.2.1 s hs ⟨a,by omega,t,by simpa [V,Nat.ne_of_lt ha] using e⟩
      · intro s e
        exact Nat.lt_of_not_ge fun hs => p.2.1 s hs ⟨M,by omega,0,by simp [V,run,e]⟩
    simp [bit,p,g]
  · simp [bit,p]

end LateBasin
