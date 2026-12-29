import Proofs.WindowBridge

namespace CollatzResearch
open EntropyCut WordCover OddCharge TripleAverage
open Classical

def visits (U : Nat → Nat) (a v : Nat) := ∃ i, path U a i=v

theorem uniqueVisit (U : Nat → Nat) {x y z a d : Nat}
    (free : ∀ u v, path U x u = path U x v → u=v)
    (sy : Sync U x y) (sz : Sync U x z)
    (p : visits U a (path U y d)) (q : visits U a (path U z d)) :
    path U y d = path U z d := by
  obtain ⟨i,r⟩ := p
  obtain ⟨j,s⟩ := q
  by_cases h : i=j
  · subst j; exact r.symm.trans s
  by_cases g : i<j
  · exfalso
    apply syncAntichain U free sy sz d (k:=j-i) (by omega)
    rw [← r,← EntropyCut.add,Nat.add_sub_of_le (by omega : i≤j),s]
  · exfalso
    apply syncAntichain U free sz sy d (k:=i-j) (by omega)
    rw [← s,← EntropyCut.add,Nat.add_sub_of_le (by omega : j≤i),r]

theorem exclusiveBill (P : Nat → Prop) (m : Nat)
    (u : ∀ i<m, ∀ j<m, P i → P j → i=j) :
    bill (fun i => bit (P i)) m ≤ 1 := by
  induction m with
  | zero => simp [bill]
  | succ n ih =>
    rw [bill]
    by_cases p : P n
    · have z : bill (fun i => bit (P i)) n = bill (fun _ => 0) n := by
        apply Competition.sumEq
        intro i h
        have no : ¬P i := fun t => Nat.ne_of_lt h (u i (by omega) n (by omega) t p)
        simp [bit,no]
      rw [z,Competition.empty]; simp [bit,p]
    · simpa [bit,p] using ih (fun i a j b => u i (by omega) j (by omega))

/-- Each sample pays at most once, even for different landing thresholds. -/
theorem visitMass (U y a w : Nat → Nat) (x d m n : Nat)
    (free : ∀ u v, path U x u = path U x v → u=v)
    (sync : ∀ i<m, Sync U x (y i))
    (inj : ∀ i<m, ∀ j<m, path U (y i) d = path U (y j) d → i=j)
    (P : Nat → Nat → Prop)
    (hit : ∀ i<m, ∀ j<n, P i j → visits U (a j) (path U (y i) d)) :
    bill (fun i => bill (fun j => w j * bit (P i j)) n) m ≤ bill w n := by
  rw [swap (fun i j => w j * bit (P i j))]
  apply HubVariance.mono
  intro j hj
  rw [scale]
  have h := exclusiveBill (fun i => P i j) m (fun i hi k hk p q =>
    inj i hi k hk (uniqueVisit U free (sync i hi) (sync k hk)
      (hit i hi j hj p) (hit k hk j hj q)))
  simpa using Nat.mul_le_mul_left (w j) h

end CollatzResearch
