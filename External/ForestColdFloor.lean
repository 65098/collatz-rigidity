import ForestColdPalette
namespace ForestColdFloor

def point (u v S x : ℕ) := u*(S*x)/v

theorem band {u v S x y : ℕ} (p : 0<v) :
    |(v:ℤ)*((point u v S x:ℤ)-point u v S y)-(u:ℤ)*(((S*x:ℕ):ℤ)-(S*y:ℕ))| < v := by
  have X := Nat.mod_add_div (u*(S*x)) v
  have Y := Nat.mod_add_div (u*(S*y)) v
  have a := Nat.mod_lt (u*(S*x)) p
  have b := Nat.mod_lt (u*(S*y)) p
  have c := Nat.zero_le (u*(S*x)%v)
  have d := Nat.zero_le (u*(S*y)%v)
  zify at X Y a b c d
  unfold point
  rw [abs_lt,mul_sub,mul_sub]
  push_cast
  omega

theorem space {u v S x y L : ℕ} (p : 0<v) (h : v*L≤u*S) (b : x<y) :
    point u v S x+L≤point u v S y := by
  unfold point
  apply (Nat.le_div_iff_mul_le p).mpr
  rw [Nat.add_mul,mul_comm L]
  calc
    _ ≤ u*(S*x)+u*S := Nat.add_le_add (Nat.div_mul_le_self _ _) h
    _ = u*S*(x+1) := by ring
    _ ≤ u*(S*y) := by rw [←mul_assoc u S y];exact Nat.mul_le_mul_left _ b

theorem upper {u v S x N H : ℕ} (p : 0<v) (t : 0<u*S) (h : u*S*N≤v*H) (b : x<N) :
    point u v S x<H := by
  apply (Nat.div_lt_iff_lt_mul p).mpr
  rw [←mul_assoc,mul_comm H]
  exact (Nat.mul_lt_mul_of_pos_left b t).trans_le h

open Lean in
run_cmd do
  for (n,dep) in #[(`ForestColdFloor.band,`Nat.mod_add_div),
      (`ForestColdFloor.space,`Nat.le_div_iff_mul_le),
      (`ForestColdFloor.upper,`Nat.div_lt_iff_lt_mul)] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext,`Classical.choice,`Quot.sound].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestColdFloor
