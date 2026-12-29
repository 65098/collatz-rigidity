-- Lean 4.30.0-rc2. Variable-clock skew detects the first bit outside one arm.
import IslandPortBranch
namespace IslandPortSplit
open IslandPortAverage IslandRestart IslandPortLock IslandPortShear CrossScale Clock24
open IslandPortBranch Classical
noncomputable section

theorem recover {x X D i t T : ℕ} (p : i≤t) (q : i≤T)
    (w : err x D t=err X D T) : x%2^i=X%2^i := by
  have aux {x X t T : ℕ} (p : i≤t) (q : i≤T) (g : x≤X)
      (w : err x D t=err X D T) : x%2^i=X%2^i := by
    unfold err OddCharge.top OddCharge.base at w
    push_cast at w
    field_simp at w
    let A := 3^odds x t
    let B := 3^odds X T
    have eq : 2^T*run X T*A+A*B*x=2^t*run x t*B+A*B*X := by
      unfold A B
      exact_mod_cast (by linarith : (2:ℝ)^T*run X T*3^odds x t+3^odds x t*3^odds X T*x=
        2^t*run x t*3^odds X T+3^odds x t*3^odds X T*X)
    have c (j : ℕ) : Nat.Coprime (2^i) (3^j) :=
      ((by decide : Nat.Coprime 2 3).pow_left _).pow_right _
    apply (Nat.modEq_iff_dvd' g).mpr
    apply ((c (odds x t)).mul_right (c (odds X T))).dvd_of_dvd_mul_left
    have u : 2^i ∣ 2^T*run X T*A := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 q) _) _
    have v : 2^i ∣ 2^t*run x t*B := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 p) _) _
    change 2^i ∣ A*B*(X-x)
    rw [Nat.mul_sub,show A*B*X-A*B*x=2^T*run X T*A-2^t*run x t*B by omega]
    exact Nat.dvd_sub u v
  rcases le_total x X with g|g
  · exact aux p q g w
  exact (aux q p g w.symm).symm

theorem agreeHit {x X i j : ℕ} (D : ℕ) (e : x%2^i=X%2^i) (l : j ≤ i) :
    Hit D x j ↔ Hit D X j := by
  have d := Nat.pow_dvd_pow 2 l
  have u : x%2^j=X%2^j := by rw [← Nat.mod_mod_of_dvd x d,e,Nat.mod_mod_of_dvd X d]
  have a (z : ℕ) : odds z j=odds (z%2^j) j := by
    simpa only [Nat.mod_add_div] using (DeepFork.shadow (z%2^j) (z/2^j) j).1
  unfold Hit;rw [a x,u,← a X]

theorem times {x X i j J D : ℕ} (e : x%2^i=X%2^i) (s : First D x j) (t : First D X J) :
    min j i=min J i := by
  by_cases a : j<J
  · have b : i<j := by
      by_contra! h
      exact t.2 j a ((agreeHit D e h).mp s.1)
    omega
  by_cases b : J<j
  · have c : i<J := by
      by_contra! h
      exact s.2 J b ((agreeHit D e h).mpr t.1)
    omega
  omega

theorem splitBit {x X i j J k K D : ℕ} (e : x%2^i=X%2^i)
    (s : First D x j) (t : First D X J) (a : First D (x+1) k) (b : First D (X+1) K)
    (v : min j k ≤ i) (u : i<max j k) (w : skew x D j k=skew X D J K) :
    x%2^(i+1)=X%2^(i+1) := by
  have f : (x+1)%2^i=(X+1)%2^i := Nat.ModEq.add_right 1 e
  unfold skew at w
  by_cases h : j ≤ i
  · have l : j=J := by
      have z := times e s t
      have r : J≤j := by
        by_contra! g
        exact t.2 j g ((agreeHit D e h).mp s.1)
      omega
    subst J
    have m : i<K := by
      by_contra! g
      exact a.2 K (by omega) ((agreeHit D f g).mpr b.1)
    apply Nat.ModEq.add_right_cancel' 1
    exact recover (show i+1≤k by omega) m (show err (x+1) D k=err (X+1) D K by linarith [preErr D e h])
  have l : k=K := by
    have z := times f a b
    have r : K≤k := by
      by_contra! g
      exact b.2 k g ((agreeHit D f (by omega : k ≤ i)).mp a.1)
    omega
  subst K
  have m : i<J := by
    by_contra! g
    exact s.2 J (by omega) ((agreeHit D e g).mpr t.1)
  exact recover (show i+1≤j by omega) m (show err x D j=err X D J by linarith [preErr D f (by omega : k ≤ i)])
#print axioms splitBit
end
end IslandPortSplit
