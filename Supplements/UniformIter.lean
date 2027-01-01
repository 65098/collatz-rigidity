import UniformSchedule
import IslandPortIterPool
namespace UniformIter
open UniformQuarter IslandPortIterLog IslandPortIterPool
noncomputable section
theorem rising (A : ℕ → ℕ) : Monotone (bound A) := by
  intro i j h
  unfold bound
  apply Finset.sup_mono
  intro x v
  obtain ⟨p,l⟩ := Finset.mem_filter.mp v
  exact Finset.mem_filter.mpr ⟨Finset.range_mono (by omega : i+1≤j+1) p,l.trans h⟩

def priceAt (A : ℕ → ℕ) (j : ℕ) := 16*A (j+1)
theorem reaches (A : ℕ → ℕ) (p : ∀ j, 0<A j) (j : ℕ) :
    2^j ≤ bound A (time (priceAt A) j) := by
  let g := 2^(j+1)-1
  have e : g+1=2^(j+1) := Nat.sub_add_cancel (Nat.two_pow_pos _)
  have r : delay A g=time (priceAt A) j := by
    unfold delay clock
    rw [e,Nat.log2_two_pow]
    unfold time priceAt
    rw [pow_succ,pow_succ]
    ring
  have q : g<time (priceAt A) j+1 := by
    apply Nat.lt_succ_of_le
    have t : 2^(j+1) ≤ (2^j)^2*priceAt A j := by
      rw [pow_succ]
      apply Nat.mul_le_mul (Nat.le_self_pow (by decide) _)
      unfold priceAt
      have := p (j+1)
      omega
    exact (Nat.sub_le _ _).trans (t.trans (Nat.le_self_pow (by decide) _))
  have s : g ∈ choices A (time (priceAt A) j) := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr q,r.le⟩
  have x : 2^j≤g := by unfold g;rw [pow_succ];have := Nat.two_pow_pos j;omega
  exact x.trans (Finset.le_sup (f:=id) s)

theorem unrestricted (A W : ℕ → ℕ) (p : ∀ j, 1≤A j) (w : Monotone W)
    (m : ∀ i, 2^i≤W (time A i)) (s : Summable (fun i => ActiveWalk.rate (W i) i)) :
    Summable (fun j => 1/(A j:ℝ)) := by
  let F (i : ℕ) := {t | ∃ j≥i, time A j=t}
  have nonempty (i : ℕ) : (F i).Nonempty := ⟨_,i,le_rfl,rfl⟩
  have e (i : ℕ) : ∃ v : ℕ, 1≤v ∧ v≤A i ∧ ((2^i)^2*v)^2=sInf (F i) ∧
      2^i≤W (sInf (F i)) := by
    obtain ⟨j,h,l⟩ := Nat.sInf_mem (nonempty i)
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    let v := (2^k)^2 * A (i+k)
    have f : ((2^i)^2*v)^2=sInf (F i) := by
      rw [←l,time,pow_add];unfold v;ring
    refine ⟨v,Nat.mul_pos (by positivity) (p _),?_,f,?_⟩
    · have g := f.le.trans (Nat.sInf_le (s:=F i) (m:=time A i) ⟨i,le_rfl,rfl⟩)
      unfold time at g
      by_contra! u
      exact (not_lt_of_ge g) (Nat.pow_lt_pow_left (Nat.mul_lt_mul_of_pos_left u
        (by positivity)) (by decide))
    rw [←l]
    exact (Nat.pow_le_pow_right (by decide : 0<2) h).trans (m _)
  choose B t using e
  have r : Monotone (time B) := by
    intro i j l
    rw [show time B i=sInf (F i) from (t i).2.2.1,show time B j=sInf (F j) from (t j).2.2.1]
    obtain ⟨k,h,f⟩ := Nat.sInf_mem (nonempty j)
    exact Nat.sInf_le (s:=F i) ⟨k,l.trans h,f⟩
  have z (j : ℕ) : 2^j≤W (time B j) := by
    rw [show time B j=sInf (F j) from (t j).2.2.1]
    exact (t j).2.2.2
  apply Summable.of_nonneg_of_le (fun _ => by positivity) _ (compulsory B W r (fun j => (t j).1) w z s)
  intro i
  exact one_div_le_one_div_of_le (by exact_mod_cast (t i).1 : (0:ℝ)<B i)
    (by exact_mod_cast (t i).2.1)

theorem iffValid (A : ℕ → ℕ) (p : ∀ j, 0<A j) :
    Summable (fun n => ActiveWalk.rate (bound A n) n) ↔ Valid A := by
  refine ⟨fun s => ⟨p,?_⟩,ratePaid A⟩
  have v : ∀ i, 1≤priceAt A i := fun i => Nat.mul_pos (by decide) (p _)
  have m := unrestricted _ _ v (rising A) (reaches A p) s
  apply (summable_nat_add_iff 1).mp
  convert m.mul_left 16 using 1
  funext i
  unfold priceAt
  push_cast
  have : 0 < (A (i+1):ℝ) := by exact_mod_cast p _
  field_simp
#print axioms rising
#print axioms reaches
#print axioms unrestricted
#print axioms iffValid
end
end UniformIter
