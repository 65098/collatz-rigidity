-- Lean 4.30.0-rc2. Read the actual arm and landing from a protected sample.
import StripPoolClock
namespace StripPoolReal
open GuardDualTable GuardDualSlope ForestGateFamily StripNearTest StripPoolTrace StripPoolSample
open StripPoolAfter StripPoolClock FloorVisits CrossScale Finset Classical
noncomputable section
variable {n x y z t i j r : ℕ} {P Q : Sample n}
def Track (P : Sample n) (x z t : ℕ) :=
  Landing (2^height n) x z t ∧ t≤M n ∧ z∈lot P
def Start (P : Sample n) (x : ℕ) := ∃ e∈P.2,∃ j r,r≤1 ∧ x=X ((P.1.D e.1).D e.2) j+r
theorem land (a : 2^128≤n) (p : Valid P) {e} (u : e∈P.2) (k)
    (b : r≤1) (l : Landing (2^height n) (X ((P.1.D e.1).D e.2) k+r) z t) :
    Track P (X ((P.1.D e.1).D e.2) k+r) z t := by
  have o := (facts p u).1
  have v := stay a o k b l.2.2
  refine ⟨l,v.1,mem_biUnion.mpr ⟨e,u,?_⟩⟩
  have h := StripPoolTrace.member a o k b l.2.2
  rw [l.1] at h v
  rwa [snap,dif_neg (not_lt.mpr l.2.1),max_eq_right v.2] at h
theorem endpoint (a : 2^128≤n) (p : Valid P) {e} (u : e∈P.2) (k) (b) :
    out ((P.1.D e.1).D e.2) k b∈lot P := by
  obtain ⟨_,_,l,r,_⟩ := (facts p u).1.2 k
  cases b
  · exact (land a p u k (by decide : 0≤1) l).2.2
  exact (land a p u k (le_refl 1) r).2.2
theorem read (a : 2^128≤n) (p : Valid P) (s : Start P x) :
    ∃ z t, Track P x z t := by
  obtain ⟨e,u,k,r,b,rfl⟩ := s
  obtain ⟨_,_,l,q,_⟩ := (facts p u).1.2 k
  rcases Nat.eq_zero_or_pos r with h|h
  · subst r;exact ⟨_,_,land a p u k b l⟩
  rw [show r=1 by omega];exact ⟨_,_,land a p u k le_rfl q⟩

theorem separated (a : 2^128≤n) (p : Valid P) (q : Valid Q)
    (far : ∀ z∈lot P,∀ v∈lot Q,Strong n z v) (s : Start P x) (d : Start Q y) :
    ∃ z t v u, Track P x z t ∧ Track Q y v u ∧
      (∀ i≤t+early n,∀ j≤u+early n,run x i≠run y j) ∧
      ∀ i j,Within n z t i → Within n v u j → run x i≠run y j := by
  obtain ⟨z,t,l⟩ := read a p s
  obtain ⟨v,u,r⟩ := read a q d
  have f := fun i j => whole (i:=i) (j:=j) a (far _ l.2.2 _ r.2.2) l.1 r.1 l.2.1 r.2.1
  exact ⟨z,t,v,u,l,r,fun i b j c => f i j (free a (inside a p l.2.2) b)
    (free a (inside a q r.2.2) c),f⟩
#print axioms endpoint
#print axioms separated
end
end StripPoolReal
