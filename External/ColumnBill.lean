import NearColumns
namespace ColumnBill
open Finset Classical CrossScale Clock24 NearLanding NearSites PooledSource NearColumns
noncomputable section
variable {n H k b t v x : ℕ}

def cohort (n H k b t v : ℕ) := (normal n H k k).filter fun x =>
  x%2^t=v ∧ run x t ∈ sites n H k b

def fee (n H k b t v : ℕ) :=
  min (length (100*n) t) (col n H k b t v).card

def bill (n H k t v : ℕ) := ∑ b ∈ boxes n k t v, fee n H k b t v
def total (n H k : ℕ) := ∑ t ∈ range (20*k+1), ∑ v ∈ range (2^t), bill n H k t v

theorem price (w : t ≤ 100*n) (B : b ∈ cuts n k) :
    (cohort n H k b t v).card ≤ if b ∈ boxes n k t v then fee n H k b t v else 0 := by
  have loc {x} (X : x ∈ cohort n H k b t v) :
      b ∈ boxes n k t v ∧ run x t ∈ col n H k b t v := by
    obtain ⟨a,e,z⟩ := mem_filter.mp X
    subst v
    exact locate w B (mem_filter.mp a).1 z
  split
  · apply le_min
    · let L := length (100*n) t
      have g : (Ico L (L+L)).card = L := by rw [Nat.card_Ico];omega
      apply le_trans _ g.le
      apply card_le_card_of_injOn (fun x => x/2^t)
      · intro x X
        have a := (mem_filter.mp (mem_filter.mp (mem_filter.mp X).1).1).1
        obtain ⟨l,r⟩ := mem_Ico.mp a
        have e : L*2^t = 2^(100*n) := by unfold L length;rw [←pow_add,Nat.sub_add_cancel w]
        apply mem_Ico.mpr
        rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos _),Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _),
          add_mul,e]
        exact ⟨l,r⟩
      intro x X y Y a
      change x/2^t = y/2^t at a
      have e := Nat.mod_add_div x (2^t)
      rw [(mem_filter.mp X).2.1,←(mem_filter.mp Y).2.1,a,Nat.mod_add_div] at e
      exact e.symm
    apply card_le_card_of_injOn (fun x => run x t)
    · exact fun _ h => (loc h).2
    exact fun _ X _ Y a => NearColumns.unique
      ((mem_filter.mp X).2.1.trans (mem_filter.mp Y).2.1.symm) a
  · rename_i h
    exact (card_eq_zero.mpr (eq_empty_of_forall_notMem (fun _ X => h (loc X).1))).le

theorem reaches (p : 2 ≤ k) (d : 20*k ≤ 100*n) (B : b ∈ cuts n k)
    (X : x ∈ normal n H k k) : ∃ t ≤ 20*k, run x t ∈ sites n H k b := by
  obtain ⟨l,h⟩ := mem_Icc.mp B
  have u := (descent p d le_rfl X).trans (Nat.pow_le_pow_right (by decide) l)
  obtain ⟨t,e,f⟩ := FloorUnion.least (P:=fun j => run x j ≤ 2^b) ⟨_,u⟩
  have g : FloorVisits.Landing (2^b) x (run x t) t :=
    ⟨rfl,e,fun i I => lt_of_not_ge fun w => (f i w).not_gt I⟩
  have a := (mem_filter.mp X).1
  refine ⟨t,f _ u,mem_filter.mpr ⟨mem_Icc.mpr ⟨?_,e⟩,x,a,t,f _ u,g⟩⟩
  cases t with
  | zero =>
    have m := (mem_Ico.mp (mem_filter.mp a).1).1
    exact (Nat.pow_le_pow_right (by decide) (by omega : b-1 ≤ 100*n)).trans m
  | succ t =>
    have j := g.2.2 t (Nat.lt_succ_self _)
    have : 2^b = 2^(b-1)*2 := by rw [←pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ b)]
    rw [run]
    unfold T
    split <;> omega

theorem cover (p : 2 ≤ k) (d : 20*k ≤ 100*n) :
    (k+1)*(normal n H k k).card ≤ total n H k := by
  have row (b) (B : b ∈ cuts n k) :
      (normal n H k k).card ≤ ∑ t ∈ range (20*k+1), ∑ v ∈ range (2^t),
        if b ∈ boxes n k t v then fee n H k b t v else 0 := by
    have sub : normal n H k k ⊆ (range (20*k+1)).biUnion fun t =>
        (range (2^t)).biUnion fun v => cohort n H k b t v := by
      intro x X
      obtain ⟨t,w,z⟩ := reaches p d B X
      exact mem_biUnion.mpr ⟨t,mem_range.mpr (by omega),mem_biUnion.mpr
        ⟨x%2^t,mem_range.mpr (Nat.mod_lt _ (Nat.two_pow_pos _)),mem_filter.mpr ⟨X,rfl,z⟩⟩⟩
    apply ((card_le_card sub).trans card_biUnion_le).trans
    apply sum_le_sum
    intro t T
    have := mem_range.mp T
    exact card_biUnion_le.trans (sum_le_sum fun _ _ => price (by omega) B)
  have a := sum_le_sum row
  have u : (cuts n k).card = k+1 := by unfold cuts;rw [Nat.card_Icc];omega
  rw [sum_const,u,smul_eq_mul,sum_comm] at a
  apply a.trans
  apply sum_le_sum
  intro t _
  rw [sum_comm]
  apply sum_le_sum
  intro v _
  rw [←sum_filter]
  have eq : ((cuts n k).filter fun b => b ∈ boxes n k t v) = boxes n k t v := by
    ext i
    simp [boxes]
  rw [eq]
  exact le_rfl
#print axioms cover
end
end ColumnBill
