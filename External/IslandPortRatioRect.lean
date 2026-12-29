-- Lean 4.30.0-rc2. One common residue budget over ALL replacement tables.
import IslandPortRatioLive
import StripRectThrough
namespace IslandPortRatioRect
open IslandPortRatioTree StripRectThrough StripTriNetwork GuardDualTable ForestGateFamily
open StripGateBridge StripTriGraph StripBucketJoint StripGatePixel Finset Classical
noncomputable section
variable {n : ℕ} {F : Data n} {j r k : Fin (n+1)} {L R : Finset ℕ}
def stop (n m : ℕ) := m+1-precision n
def residue (E : Data n) (b : Fin (n+1)) := X E b%2^stop n (E.h b)
def rep (F : Data n) (j r k : Fin (n+1)) (v x : ℕ) :=
  ∃ (S : Finset ℕ) (D : ℕ → Data n), ready S D ∧
    ∃ i∈S, ∃ a b c, (D i).h a=F.h j ∧ (D i).h b=F.h r ∧ (D i).h c=F.h k ∧
    code (D i) a b c=code F j r k ∧ (D i).v c=v ∧ residue (D i) b=x
def pool (F : Data n) (j r k : Fin (n+1)) (R : Finset ℕ) :=
  (range (2^stop n (F.h r))).filter fun x => ∃ v∈R, rep F j r k v x
theorem cover (w : Box F j r k L R) {v : ℕ} (t : v∈R) :
    ∃ x∈pool F j r k R, rep F j r k v x := by
  obtain ⟨S,D,g,i,u,a,b,c,z,m,h,e,f⟩ := StripRectThrough.lift w w.1 t
  have p : rep F j r k v (residue (D i) b) := ⟨S,D,g,i,u,a,b,c,z,m,h,e,congrArg Prod.snd f,rfl⟩
  exact ⟨_,mem_filter.mpr ⟨mem_range.mpr (by rw [← m];exact Nat.mod_lt _ (Nat.two_pow_pos _)),v,t,p⟩,p⟩
theorem unique (l : F.h k<F.h r) {v u x : ℕ} (f : rep F j r k v x)
    (g : rep F j r k u x) : v=u := by
  obtain ⟨S,D,s,i,p,a,b,c,_,m,h,t,rfl,y⟩ := f
  obtain ⟨W,E,w,o,q,d,e,z,_,m',h',t',rfl,y'⟩ := g
  have high := congrArg Prod.snd (t.trans t'.symm)
  change hi (D i) b=hi (E o) e at high
  have low := y.trans y'.symm
  unfold residue stop at low
  unfold hi digit at high
  rw [m,m'] at low high
  let B := 2^(F.h r+1-precision n)
  have same : X (D i) b=X (E o) e := (Nat.mod_add_div _ B).symm.trans
    ((congrArg₂ Nat.add low (congrArg (B * ·) high)).trans (Nat.mod_add_div _ B))
  have same' := congrArg (fun n => n%2^(F.h k+1)) same
  change X (D i) b%2^(F.h k+1)=X (E o) e%2^(F.h k+1) at same'
  unfold X prefixAt at same'
  rw [m,m',Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (Nat.succ_le_succ l.le)),
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (Nat.succ_le_succ l.le))] at same'
  have r0 : X (D i) c=X (E o) z := by unfold X prefixAt;rw [h,h'];exact same'
  have A := (ok (ForestLateTable.source s.1.1.1 p)).2 c
  have C := (ok (ForestLateTable.source w.1.1.1 q)).2 z
  have left := A.2.2.2.1
  rw [r0] at left
  exact ForestGateFiber.unique left C.2.2.2.1

theorem lower (w : Box F j r k L R) (l : F.h k<F.h r) : R.card ≤ (pool F j r k R).card := by
  choose! f h p using (fun v t => cover w (v:=v) t)
  exact card_le_card_of_injOn f h (fun i a m b e => unique l (p i a) (by rw [e];exact p m b))

theorem sum (A : Finset ℕ) {H I : ℕ} (a : A ⊆ range (2^H)) (l : I≤H) :
    (∑ x∈A, PathBudget.weight (lock A H) I x) ≤ (A.image (·%2^I)).card*2^(H-I) := by
  let P := A.image (·%2^I)
  let f := fun p => A.filter fun x => x%2^I=p
  have u : A=P.biUnion f := by
    ext x
    simp only [mem_biUnion,f,mem_filter]
    exact ⟨fun b => ⟨_,mem_image_of_mem _ b,b,rfl⟩,fun ⟨_,_,b,_⟩ => b⟩
  have d : Set.PairwiseDisjoint (P:Set ℕ) f := by
    intro i _ j _ e
    exact disjoint_left.mpr fun x s t => e ((mem_filter.mp s).2.symm.trans (mem_filter.mp t).2)
  conv_lhs => arg 1;rw [u]
  rw [sum_biUnion d,← smul_eq_mul,← sum_const]
  apply sum_le_sum
  intro i _
  apply PathBudget.subtree a (F:=lock A H) (fun _ _ => filter_subset _ _) _ l _ (filter_subset _ _)
  · exact fun x s y t => (mem_filter.mp s).2.trans (mem_filter.mp t).2.symm
  intro x b t z y c e
  obtain ⟨_,k,p,q,h⟩ := mem_filter.mp z
  exact by_contra (fun r => q (IslandPortRatioFork.fork p e r (h x b rfl) (h y c e)))
def slots (A : Finset ℕ) (H I x : ℕ) := ((lock A H x).filter (fun t => I≤t)).card

theorem cross (w : Box F j r k L R) (l : F.h k<F.h r) (m : ℕ)
    (u : ∀ x∈pool F j r k R,
      m≤slots (pool F j r k R) (stop n (F.h r)) (stop n (F.h k)) x) :
    R.card*2^m ≤ ((pool F j r k R).image (·%2^stop n (F.h k))).card*2^(F.h r-F.h k) := by
  let A := pool F j r k R
  let H := stop n (F.h r)
  let I := stop n (F.h k)
  have g := sum A (H:=H) (I:=I) (filter_subset _ _) (by unfold H I stop;omega)
  apply (Nat.mul_le_mul_right _ (lower w l)).trans
  rw [← smul_eq_mul,← sum_const]
  apply le_trans _ (g.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
    (by unfold H I stop;omega))))
  apply sum_le_sum
  intro x e
  exact Nat.pow_le_pow_right (by decide) (u x e)

theorem spread (w : Box F j r k L R) (l : F.h k<F.h r) (m : ℕ)
    (u : ∀ x∈pool F j r k R,
      m+n/4≤slots (pool F j r k R) (stop n (F.h r)) (stop n (F.h k)) x) :
    2^m ≤ ((pool F j r k R).image (·%2^stop n (F.h k))).card := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos (F.h r-F.h k))
  apply le_trans _ (cross w l _ u)
  apply le_trans _ (Nat.mul_le_mul_right _ w.2.2.2.1)
  rw [← pow_add,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)
#print axioms spread
#print axioms sum
end
end IslandPortRatioRect
