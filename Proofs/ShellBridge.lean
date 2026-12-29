import TernaryBand
import Proofs.ClassMerge

namespace WordClasses
open TernaryBand CrossScale Clock24 WordCover HeightGain FoldShell OddCharge OptimalShell
open Classical

theorem shellEq {d x y : Nat} (p : Shell d x) (q : Shell d y) :
    EqWord d x y ↔ run x d = run y d :=
  ⟨And.left,fun e => ⟨e,depth p q e⟩⟩

theorem uniqueEndpoint {d : Nat} {k l : Key}
    (a : k ∈ keys d (2^d) (2^d)) (b : l ∈ keys d (2^d) (2^d))
    (e : k.1=l.1) : k=l := by
  obtain ⟨i,h,rfl⟩ := (present _ _ _ _).mp a
  obtain ⟨j,g,rfl⟩ := (present _ _ _ _).mp b
  exact (same _ _ _).mp ((shellEq (by unfold Shell; omega) (by unfold Shell; omega)).mpr e)

theorem hitClass (x p b B i : Nat) (hi : i<B) :
    ClockLift.Hit x (odds x p) (b+i) ↔
      ∃ t, i ∈ members t b B (key t (2^p*run x p)) := by
  rw [ClockLift.seed x _ p rfl]
  simp only [member,hi,true_and,same]

theorem endpointMass (N d b B : Nat) :
    MultiCover.tail N d b B =
    total (keys d b B) (fun k => miss (2*N) k.1 * size d b B k) := by
  unfold size
  rw [weighted d b B _ (fun k => miss (2*N) k.1)]
  simp only [Nat.mul_one,key,MultiCover.tail]

theorem suffix (H x z t r : Nat) (e : run x t=z) :
    miss H (run x (t+r)) = miss H (run z r) := by rw [shifted,e]

theorem longest (H z R : Nat) (h : 2≤H) (S : Nat → Prop)
    (m : S R) (top : ∀ r, S r → r≤R) :
    (∀ r, S r → ¬Safe H (run z r)) ↔ ¬Safe H (run z R) := by
  refine ⟨fun a => a R m,?_⟩
  intro a r g s
  have u := frontAll h s (R-r)
  rw [← shifted,Nat.add_sub_of_le (top r g)] at u
  exact a u

theorem optimalDrop (N d : Nat) (h : 0<N) :
    MultiCover.tail N d N N = MultiCover.tail N (d+1) N N +
    bill (fun i => bit (2*N < run (N+i) d ∧ Safe (2*N) (run (N+i) (d+1)))) N := by
  rw [← OptimalShell.count _ _ h,← OptimalShell.count _ _ h,← TripleAverage.add]
  apply Competition.sumEq
  intro i _
  have p : 0<N+i := by omega
  rw [← residual N d _ h p]
  by_cases a : Won N d (N+i)
  · have c := (optimal _ (d+1) _ h p).mpr (by
      rw [run]; exact front _ _ (by omega) ((optimal _ d _ h p).mp a))
    simp [bit,a,c]
  · by_cases c : Won N (d+1) (N+i) <;> simp [bit,a,c]

theorem exactGap (N d b B : Nat) (h : 0<N) :
    MultiCover.rem N d b B = MultiCover.tail N d b B +
      bill (fun i => bit (¬ Access (fun y => b≤y ∧ y<b+B) (2*N) d (b+i) ∧
        Safe (2*N) (run (b+i) d))) B := by
  unfold MultiCover.rem MultiCover.tail
  rw [← TripleAverage.add]
  exact Competition.sumEq (fun i _ => WordCover.partition _ _ _ _ (by omega))

end WordClasses
