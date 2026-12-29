-- Lean 4.30.0-rc2. A fixed selected population. Count distinct real intermediate states
-- at a prescribed later common point, not the number of traversals of that point.
import StripPostClock
namespace StripMeetFan
open StripAnchor StripPostClock IslandPortMenuPool IslandPortMenuFee IslandPortMultiAnchor
open GuardSourceTower CrossScale Clock24 Classical
noncomputable section

abbrev Pool := ℕ → Finset ℕ
abbrev Key := ℕ × ℕ × ℕ
def keys (W : ℕ) := Finset.range (limit W) ×ˢ Finset.range (limit W) ×ˢ Finset.range (limit W)
def sources (S : Pool) (B W r : ℕ) :=
  ((S (B+W-1)).filter (fun y => y%2^B=r)).image (fun y => run y (B+W+W))
def fan (S : Pool) (B W r z : ℕ) (p : Key) :=
  (sources S B W r).filter (fun x => run x p.1=run z p.2.1 ∧ odds x p.1=p.2.2)
def small (W : ℕ) (U : Finset ℕ) := if U.card<radius W then U else ∅
def listAt (S : Pool) (B W r z : ℕ) :=
  (keys W).biUnion fun p => small W (fan S B W r z p)

theorem size (S : Pool) (B W r z : ℕ) : (listAt S B W r z).card≤2^(W/48) := by
  apply Finset.card_biUnion_le.trans
  apply (Finset.sum_le_card_nsmul _ _ (radius W) (fun p _ => ?_)).trans
  · rw [smul_eq_mul,keys,Finset.card_product,Finset.card_product,Finset.card_range]
    unfold limit radius unit
    rw [← pow_add,← pow_add,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  unfold small;split
  · omega
  simp

def Z (S : Pool) (_j _W _d c : ℕ) : Table := fun B W r => listAt S B W r (r%2^c)
def removed (S : Pool) := IslandPortMenuPool.loss StripPostClock.C (Z S)
theorem valid (S : Pool) : FitsBook StripPostClock.C (Z S) := fun _ _ _ =>
  ⟨(Finset.card_range _).le,fun _ _ _ _ _ => size _ _ _ _ _⟩
theorem paid (S : Pool) : Summable (mass (removed S)) :=
  IslandPortMenuPool.paid _ _ (valid S)

theorem excluded {S : Pool} {j W y k u : ℕ} (f : y<2^(j+1)) (v : y∉removed S j)
    (w : 96≤W) (b : j≤W^8) (s : k+W≤u) (a : u≤j) (z : k+1<2^(bits W)) :
    run (y%2^(u+1)) (u+1+W) ∉ listAt S (u+1-W) W (y%2^(u+1-W)) (y%2^(k+1)) := by
  let V : Finset ℕ := {u+1}
  have p : ∀ i∈V, W≤ i ∧ i≤j+1 := by
    intro i h;have r : i=u+1 := Finset.mem_singleton.mp h;omega
  have q : sep W V := by
    intro i h r o
    have : i=u+1 := Finset.mem_singleton.mp h
    have : r=u+1 := Finset.mem_singleton.mp o
    omega
  have h : k+1∈StripPostClock.C j W V.card := by
    simpa [StripPostClock.C,IslandPortAncestorDelay.C,V] using z
  obtain ⟨i,r,no⟩ := fails f v w b (Finset.singleton_nonempty _) p q h
  have g : i=u+1 := Finset.mem_singleton.mp r
  subst i
  unfold hit Z at no
  rwa [Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by omega : k+1≤u+1-W))] at no

theorem forced {S : Pool} {j W y k u d t : ℕ} (f : y<2^(j+1)) (v : y∉removed S j)
    (w : 96≤W) (b : j≤W^8) (s : k+W≤u) (a : u≤j) (z : k+1<2^(bits W))
    (h : y%2^(u+1)∈S u) (p : d<limit W) (q : t<limit W)
    (m : run (y%2^(u+1)) (u+1+W+d)=run (y%2^(k+1)) t) :
    let x := run (y%2^(u+1)) (u+1+W)
    let A := fan S (u+1-W) W (y%2^(u+1-W)) (y%2^(k+1)) (d,t,odds x d)
    x∈A ∧ radius W≤A.card := by
  let x := run (y%2^(u+1)) (u+1+W)
  let P := (d,t,odds x d)
  let A := fan S (u+1-W) W (y%2^(u+1-W)) (y%2^(k+1)) P
  have e : u+1-W+W=u+1 := by omega
  have t0 : x∈A := by
    rw [shifted] at m
    apply Finset.mem_filter.mpr
    refine ⟨?_,m,rfl⟩
    unfold sources
    rw [e,Nat.add_sub_cancel]
    exact Finset.mem_image.mpr ⟨_,Finset.mem_filter.mpr ⟨h,Nat.mod_mod_of_dvd _
      (Nat.pow_dvd_pow 2 (Nat.sub_le _ _))⟩,rfl⟩
  refine ⟨t0,le_of_not_gt fun L => ?_⟩
  apply excluded f v w b s a z
  have key : P∈keys W := Finset.mem_product.mpr ⟨Finset.mem_range.mpr p,
    Finset.mem_product.mpr ⟨Finset.mem_range.mpr q,Finset.mem_range.mpr
      ((StripLiftRisk.oddLe x d).trans_lt p)⟩⟩
  apply Finset.mem_biUnion.mpr
  refine ⟨P,key,?_⟩
  change x∈small W A
  rwa [small,if_pos L]

theorem correctionCard (S : Pool) (B W r z : ℕ) (p : Key) :
    ((fan S B W r z p).image (fun x => correction x p.1)).card =
      (fan S B W r z p).card := by
  apply Finset.card_image_iff.mpr
  have eq {x : ℕ} (t : x∈fan S B W r z p) :
      2^p.1*run z p.2.1/3^p.2.2=correction x p.1+x := by
    obtain ⟨_,m,u⟩ := Finset.mem_filter.mp t
    rw [← m,← u]
    have e : 2^p.1*run x p.1=OddCharge.loss x p.1+3^odds x p.1*x :=
      (Nat.sub_add_cancel (OddCharge.ordered x p.1)).symm
    rw [e,Nat.add_mul_div_left _ _ (by positivity)];rfl
  intro x l y q e
  have h := (eq l).symm.trans (eq q)
  dsimp only at e
  rw [e] at h;exact Nat.add_left_cancel h
#print axioms paid
#print axioms forced
#print axioms correctionCard
end
end StripMeetFan
