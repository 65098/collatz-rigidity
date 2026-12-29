-- Lean 4.30.0-rc2. The final bit costs no skew precision at a prescribed crossing time.
import IslandPortMoving
namespace IslandPortLast
open IslandPortAverage IslandPortLock IslandRestart CrossScale Clock24 OddCharge

theorem flat {x D i : ℕ} (s : First D x (i+1)) :
    err x D (i+1)=err x D i := by
  rcases update x i with ⟨e,u,v⟩|⟨e,_,_⟩
  · unfold err;rw [u,v,odds,e,Nat.add_zero]
  have a := s.1
  have b := s.2 i (by omega)
  unfold Hit at a b
  rw [odds,e,pow_succ' 3,mul_assoc,pow_succ] at a
  omega

theorem bit {x X D i : ℕ} (s : First D x (i+1)) (t : First D X (i+1))
    (q : x%2^i=X%2^i) : x%2^(i+1)=X%2^(i+1) :=
  back (D:=D) (IslandRestart.same s t) (by rw [flat s,flat t,preErr D q le_rfl])

theorem right {x X D i : ℕ} (s : First D (x+1) (i+1)) (t : First D (X+1) (i+1))
    (q : x%2^i=X%2^i) : x%2^(i+1)=X%2^(i+1) :=
  Nat.ModEq.add_right_cancel' 1 (bit s t (Nat.ModEq.add_right 1 q))

#print axioms bit
#print axioms right
end IslandPortLast
