import GuardDualOrder

namespace ForestCoreGap

theorem error {a m x y u r : ℕ} (xy : x≤y) :
    ((a*(y+u)/2^m+r)-(a*(x+u)/2^m+r)-1)*2^m ≤ a*(y-x) ∧
    a*(y-x) ≤ ((a*(y+u)/2^m+r)-(a*(x+u)/2^m+r)+1)*2^m := by
  let f := fun z => a*(z+u)/2^m
  have l (z) : f z*2^m ≤ a*(z+u) := Nat.div_mul_le_self _ _
  have h (z) : a*(z+u) < f z*2^m+2^m := by
    rw [← Nat.succ_mul]
    exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos m)).mp (Nat.lt_succ_self _)
  have e : a*(y+u)=a*(x+u)+a*(y-x) := by
    rw [← Nat.left_distrib,show x+u+(y-x)=y+u by omega]
  change ((f y+r)-(f x+r)-1)*2^m ≤ _ ∧ _ ≤ ((f y+r)-(f x+r)+1)*2^m
  rw [Nat.add_sub_add_right,Nat.sub_mul,Nat.sub_mul,one_mul,Nat.succ_mul,Nat.sub_mul]
  have := l y
  have := h y
  have := l x
  have := h x
  omega

theorem slope {a c h k m t B : ℕ} (lo : 2^B*2^t ≤ 8*(c*2^k))
    (hi : a*2^h ≤ 2^m*2^B) (gap : k+3≤h) :
    2^(h-k-3)*a*2^t ≤ c*2^m := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos (k+3))
  calc
    _ = a*(2^(h-k-3)*2^(k+3))*2^t := by ring
    _ = a*2^h*2^t := by rw [← pow_add,show h-k-3+(k+3)=h by omega]
    _ ≤ 2^m*2^B*2^t := Nat.mul_le_mul_right _ hi
    _ ≤ 2^m*(8*(c*2^k)) := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ lo
    _ = _ := by rw [pow_add]; ring

theorem shrink {a c h k m t B x y u v r s : ℕ} (xy : x≤y)
    (lo : 2^B*2^t ≤ 8*(c*2^k)) (hi : a*2^h ≤ 2^m*2^B) (gap : k+3≤h) :
    2^(h-k-3) * ((a*(y+u)/2^m+r)-(a*(x+u)/2^m+r)-1) ≤
    (c*(y+v)/2^t+s)-(c*(x+v)/2^t+s)+1 := by
  have p := (error (a:=a) (m:=m) (u:=u) (r:=r) xy).1
  have q := (error (a:=c) (m:=t) (u:=v) (r:=s) xy).2
  apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos t)
  apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos m)
  calc
    _ = 2^(h-k-3)*(((a*(y+u)/2^m+r)-(a*(x+u)/2^m+r)-1)*2^m)*2^t := by ring
    _ ≤ 2^(h-k-3)*(a*(y-x))*2^t := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ p)
    _ = 2^(h-k-3)*a*2^t*(y-x) := by ring
    _ ≤ c*2^m*(y-x) := Nat.mul_le_mul_right _ (slope lo hi gap)
    _ = c*(y-x)*2^m := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ q

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestCoreGap.error, #[`Nat.div_lt_iff_lt_mul, `Nat.div_mul_le_self]),
      (`ForestCoreGap.slope, #[`Nat.le_of_mul_le_mul_right]),
      (`ForestCoreGap.shrink, #[`ForestCoreGap.error, `ForestCoreGap.slope])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end ForestCoreGap
