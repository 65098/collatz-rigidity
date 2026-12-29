import StreamEntry
namespace StreamTransfer
open Finset Classical CrossScale Clock24 StreamClock StreamRare StreamEntry StreamEdge StreamPush
open IslandPortRatioFutureTail SyracuseSmooth
noncomputable section
variable {d m k : ℕ} {P : ℕ → Prop} {Z : Finset ℕ}

def starts (P : ℕ → Prop) (d : ℕ) := (shell d).filter P

def error (m : ℕ) : ℝ :=
  4/16^m + 8*(costAll m + (40*m+1:ℝ)*(4*err m))

theorem persist (a : 20*m≤d) (g : ∀ x, P x → P (T x) ∨ T x ∈ Z)
    (s : ∀ z ∈ Z, z < low d m) {x t : ℕ} (u : x ∈ starts P d) (w : t ≤ 20*m) : P (run x t) := by
  induction t with
  | zero => exact (mem_filter.mp u).2
  | succ t ih =>
    have h := (span (mem_filter.mp u).1 w a).1
    rw [run] at h ⊢
    exact (g _ (ih (by omega))).resolve_right (fun y => h.not_gt (s _ y))

theorem bill (a : 20*m≤d) (g : ∀ x, P x → P (T x) ∨ T x ∈ Z)
    (s : ∀ z ∈ Z, z < low d m) :
    (starts P d).card ≤ (bad (d+1) (20*m) (2^(4*m))).card +
      ∑ y ∈ box P (low d m) (high d m), loads d m y := by
  let B := box P (low d m) (high d m)
  let F := fun y => (range (20*m+1)).biUnion fun t => fiber d m t y
  have l : starts P d ⊆ bad (d+1) (20*m) (2^(4*m)) ∪ B.biUnion F := by
    intro x u
    by_cases h : x ∈ bad (d+1) (20*m) (2^(4*m))
    · exact mem_union_left _ h
    have v := (mem_filter.mp u).1
    obtain ⟨i,w,q⟩ := clock (early v h)
    have j : run x i ∈ B := mem_filter.mpr ⟨mem_Ico.mpr (span v w a),persist a g s u w⟩
    exact mem_union_right _ (mem_biUnion.mpr ⟨_,j,mem_biUnion.mpr
      ⟨i,mem_range.mpr (by omega),mem_filter.mpr ⟨v,q,rfl⟩⟩⟩)
  apply ((card_le_card l).trans (card_union_le ..)).trans
  exact Nat.add_le_add_left (card_biUnion_le.trans (sum_le_sum (fun _ _ => card_biUnion_le))) _

theorem plain (a : 20*m≤d) (g : ∀ x, P x → P (T x) ∨ T x ∈ Z)
    (s : ∀ z ∈ Z, z < low d m) :
    ((starts P d).card:ℝ)/2^d ≤ 4/16^m + 8*∑ y ∈ box P (low d m) (high d m), localMass m y := by
  have w := bill a g s
  apply (div_le_div_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr w) (by positivity : (0:ℝ)≤2^d)).trans
  rw [Nat.cast_add,add_div,Nat.cast_sum,sum_div,mul_sum]
  apply add_le_add (frac d m (cost (d+1) (20*m) (2^(4*m)) (by omega) (Nat.two_pow_pos _)))
  exact sum_le_sum fun y u => StreamEntry.price a
    ((Nat.two_pow_pos _).trans_le (mem_Ico.mp (mem_filter.mp u).1).1)

theorem transfer (p : 1≤m) (a : 5000*m ≤ d) (q : 1≤k)
    (h : ∀ x, P x → 2^(4*k) ≤ x) (z : ∀ y ∈ Z, 0<y)
    (g : ∀ x, P x → P (T x) ∨ T x ∈ Z) (s : ∀ y ∈ Z, y < low d m) :
    ((starts P d).card:ℝ)/2^d ≤ error m + 16000*m*(amount Z + StreamCost.tail k) := by
  have j := plain (by omega : 20*m≤d) g s
  have u := localBound (d:=d) p a (S:=box P (low d m) (high d m)) (filter_subset ..)
  have l : low d m ≤ high d m := Nat.pow_le_pow_right (by decide) (by omega)
  have r := push q h z g (2000*m) l
  push_cast at r
  unfold error
  linarith only [j,u,r,upper p a]
#print axioms transfer
end
end StreamTransfer
