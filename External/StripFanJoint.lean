-- Lean 4.30.0-rc2. A genuine fan of distinct terminal states, all coming from a specified harmonic stage.
import StripMeetFan
import StripHarmonicTree
namespace StripFanJoint
open StripHarmonicTree StripMeetFan GuardSourceTower StripPostClock IslandPortMenuFee
open GateTest CrossScale Clock24 Classical
noncomputable section

theorem spread {U : Finset ℕ} {W d a : ℕ} (l : radius W≤U.card)
    (p : ∀ x∈U, run x d=a) : 120*StripPostClock.unit W≤17*d+95 := by
  have h (y : ℕ) : (U.filter fun x => id x=y).card≤1 := by
    apply Finset.card_le_one.mpr
    intro x b z c
    exact (Finset.mem_filter.mp b).2.trans (Finset.mem_filter.mp c).2.symm
  have z := StripInverse.capacity h d {a}
  rw [Finset.filter_true_of_mem (by intro x t;simpa using p x t),Finset.card_singleton,one_mul,
    one_mul,show 8=2^3 by decide,← pow_add] at z
  have e := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (l.trans z)
  omega

variable (K : ℕ → ℕ → ℕ → ℕ) (A : ℕ → ℕ) (R : ℝ) (n : ℕ)
def keep (j : ℕ) := (stage K A R (n+1) j \ StripPostClock.bad j) \
  StripMeetFan.removed (stage K A R n) j

theorem survives (c : ∃ x, 0<x ∧ ¬Converges x) (v : IslandPortIterLog.Valid A) :
    ¬Summable (mass (keep K A R n)) :=
  ForestRich.remove (ForestRich.remove (StripHarmonicTree.survives K A R c v (n+1))
    StripPostClock.paid) (StripMeetFan.paid _)

theorem prior {j y : ℕ} (p : y∈keep K A R n j) :
    R < StripHarmonic.old (stage K A R n) j y :=
  (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp p).1).1).2

theorem joint {j y W k u d t : ℕ} (p : y∈keep K A R n j)
    (w : 96≤W) (b : j≤W^8) (s : k+W≤u) (a : u≤j) (z : k+1<2^(bits W))
    (h : y%2^(u+1)∈stage K A R n u) (l : d<limit W) (q : t<limit W)
    (m : run (y%2^(u+1)) (u+1+W+d)=run (y%2^(k+1)) t) :
    let x := run (y%2^(u+1)) (u+1+W)
    let F := fan (stage K A R n) (u+1-W) W (y%2^(u+1-W)) (y%2^(k+1)) (d,t,odds x d)
    x∈F ∧ radius W≤F.card ∧ radius W≤(F.image (fun v => correction v d)).card ∧
    120*StripPostClock.unit W≤17*d+95 ∧ radius W≤correction x d ∧
    ∃ i<d, IslandRestart.First (4*StripPostClock.unit W) x i ∧
      2^(4*StripPostClock.unit W)*run x i≤x+i*2^(4*StripPostClock.unit W) := by
  obtain ⟨v,e⟩ := Finset.mem_sdiff.mp p
  obtain ⟨r,g⟩ := Finset.mem_sdiff.mp v
  have f := Finset.mem_range.mp (GuardBloomCost.fitsPool _ (member K A R r).1)
  obtain ⟨z0,z1⟩ := StripMeetFan.forced f e w b s a z h l q m
  refine ⟨z0,z1,?_,spread (a:=run (y%2^(k+1)) t) z1
    (fun _ t0 => (Finset.mem_filter.mp t0).2.1),necessary f g w b s a z l q m⟩
  exact z1.trans_eq (correctionCard _ _ _ _ _ _).symm

#print axioms spread
#print axioms survives
#print axioms joint
end
end StripFanJoint
