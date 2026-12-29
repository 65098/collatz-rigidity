import GuardLinkJumpBatch
namespace ForestJumpRatio
open ForestPoolPairs IslandPortRatioRelay GuardLinkJumpSafe GuardLinkJump StripTriStamp
noncomputable section
variable {n : ℕ}
def odd (P : Pair n) (j : Col n) (b : Bool) :=
  if b then GuardDualTable.p (row P) j else GuardDualTable.o (row P) j
def clock (P : Pair n) (j : Col n) (b : Bool) :=
  if b then (row P).t j else (row P).m j

theorem smallPlain {n d : ℕ} (P : Pair n) (x y : ℕ) (j l : Col n) (b : Bool)
    (h : odd P j b ≤ odd P l b+d/3) (g : odd P l b≤odd P j b+d/3)
    (r : clock P j b≤clock P l b+d/3) (s : clock P l b≤clock P j b+d/3) :
    ∃ u v : ℤ, 0<u ∧ 0<v ∧ ratio (slot P x y j b) (slot P x y l b) u v ∧
      min u v ≤ (2:ℤ)^d := by
  let u := (3:ℤ)^(odd P l b-odd P j b)*2^(clock P j b-clock P l b)
  let v := (3:ℤ)^(odd P j b-odd P l b)*2^(clock P l b-clock P j b)
  refine ⟨u,v,by unfold u;positivity,by unfold v;positivity,?_,?_⟩
  · have A (i : Col n) : (slot P x y i b).A=(3:ℤ)^odd P i b := by
      cases b <;> change ((3^_:ℕ):ℤ)=(3:ℤ)^_ <;> push_cast <;> rfl
    have M (i : Col n) : (slot P x y i b).M=(2:ℤ)^clock P i b := by
      cases b <;> change ((2^_:ℕ):ℤ)=(2:ℤ)^_ <;> push_cast <;> rfl
    unfold ratio u v
    rw [A,A,M,M,mul_right_comm _ ((2:ℤ)^_) ((3:ℤ)^_),←pow_add,mul_assoc,←pow_add,
        mul_right_comm ((3:ℤ)^_) ((2:ℤ)^_) ((3:ℤ)^_),←pow_add,mul_assoc,←pow_add]
    congr 2 <;> omega
  · have bd (i k : ℕ) (p : i≤d/3) (q : k≤d/3) : (3:ℤ)^i*2^k ≤ 2^d := by
      calc
        _ ≤ ((2:ℤ)^2)^i*2^k := mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (by decide) (by decide) _) (by positivity)
        _ ≤ (2:ℤ)^d := by rw [←pow_mul,←pow_add];exact pow_le_pow_right₀ (by decide) (by omega)
    have U : u≤2^d := bd _ _ (by omega) (by omega)
    have V : v≤2^d := bd _ _ (by omega) (by omega)
    exact min_le_max.trans (max_le U V)

theorem small {n d : ℕ} (P : Pair n) (x y : ℕ) (j l : Col n) (b : Bool)
    (h : odd P j b ≤ odd P l b+d/3) (g : odd P l b≤odd P j b+d/3)
    (r : clock P j b≤clock P l b+d/3) (s : clock P l b≤clock P j b+d/3) :
    ∃ u v : ℤ, 0<u ∧ 0<v ∧ ratio (slot P x y j b) (slot P x y l b) u v ∧
      min u v ≤ (2:ℤ)^d*(radix n:ℤ) := by
  obtain ⟨u,v,U,V,e,w⟩ := smallPlain P x y j l b h g r s
  exact ⟨u,v,U,V,e,w.trans (le_mul_of_one_le_right (by positivity)
    (by unfold radix;push_cast;exact one_le_pow₀ (by decide)))⟩
end
open Lean in
run_cmd do
  for (n, dep) in #[(`ForestJumpRatio.smallPlain,`pow_add),(`ForestJumpRatio.small,`ForestJumpRatio.smallPlain)] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestJumpRatio
