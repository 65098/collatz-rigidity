-- Lean 4.30.0-rc2. Strengthens PrefixTree.branch with a heavy-child budget.
import IslandPortLock
namespace IslandPortBranch


private theorem heavy (A : Finset ℕ) (f : ℕ → ℕ) (p : ∀ x, f x < 2) :
    ∃ b : ℕ, A.card ≤ 2*(A.filter fun y => f y = b).card := by
  let B := fun b => A.filter (fun y => f y = b)
  have sub : A ⊆ B 0 ∪ B 1 := by
    intro x hx
    have := p x
    simp [B,hx]
    omega
  have q := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  by_cases e : (B 0).card ≤ (B 1).card
  · exact ⟨1, show A.card ≤ 2*(B 1).card by omega⟩
  exact ⟨0, show A.card ≤ 2*(B 0).card by omega⟩

def node (S : Finset ℕ) (x i : ℕ) := S.filter fun y => y%2^i=x%2^i
def thin (S : Finset ℕ) (x i : ℕ) := 3*(node S x i).card≤4*(node S x (i+1)).card
open Classical
noncomputable def debt (S : Finset ℕ) (x i : ℕ) :=
  ((Finset.range i).filter (thin S x)).card

theorem agree {x z H : ℕ} (S : Finset ℕ) (e : z%2^H=x%2^H) (i : ℕ) (u : i≤H) :
    node S z i=node S x i := by
  have d := Nat.pow_dvd_pow 2 u
  have f : z%2^i=x%2^i := by
    rw [← Nat.mod_mod_of_dvd z d,e,Nat.mod_mod_of_dvd x d]
  unfold node;rw [f]

theorem equal {x z H : ℕ} (S : Finset ℕ) (e : z%2^H=x%2^H) (i : ℕ) (u : i≤H) :
    debt S z i=debt S x i := by
  unfold debt
  congr 1
  apply Finset.filter_congr
  intro j h
  have := Finset.mem_range.mp h
  unfold thin
  rw [agree S e j (by omega),agree S e (j+1) (by omega)]

theorem branch (S : Finset ℕ) (H : ℕ) (p : S.Nonempty) :
    ∃ x ∈ S, ∀ i ≤ H, S.card ≤ 2^i * (node S x i).card ∧
      2^debt S x i*S.card^2 ≤ 4^i*(node S x i).card^2 := by
  induction H with
  | zero =>
    obtain ⟨x,hx⟩ := p
    refine ⟨x,hx,fun i hi => ?_⟩
    simp [show i=0 by omega, Nat.mod_one,node,debt]
  | succ H ih =>
    obtain ⟨x,hx,prev⟩ := ih
    let A := S.filter fun y => y%2^H=x%2^H
    have a : 0 < A.card := Finset.card_pos.mpr ⟨x,Finset.mem_filter.mpr ⟨hx,rfl⟩⟩
    let f := fun y : ℕ => y/2^H%2
    obtain ⟨b,q⟩ := heavy A f (fun y => Nat.mod_lt _ (by decide))
    obtain ⟨z,hz⟩ := Finset.card_pos.mp (show 0 < (A.filter fun y => f y=b).card by omega)
    obtain ⟨za,zb⟩ := Finset.mem_filter.mp hz
    obtain ⟨zs,ze⟩ := Finset.mem_filter.mp za
    refine ⟨z,zs,fun i l => ?_⟩
    rcases eq_or_lt_of_le l with rfl|u
    · have sub : (A.filter fun y => f y=b) ⊆
          S.filter fun y => y%2^(H+1)=z%2^(H+1) := by
        intro y hy
        obtain ⟨ya,yb⟩ := Finset.mem_filter.mp hy
        obtain ⟨ys,ye⟩ := Finset.mem_filter.mp ya
        refine Finset.mem_filter.mpr ⟨ys,?_⟩
        unfold f at yb zb
        rw [pow_succ,Nat.mod_mul,Nat.mod_mul (x:=z),ye,ze,yb,zb]
      have h₁ : (node S z H).card≤2*(node S z (H+1)).card := by
        rw [agree S ze H le_rfl]
        exact q.trans (Nat.mul_le_mul_left _ (Finset.card_le_card sub))
      have old := prev H le_rfl
      rw [← agree S ze H le_rfl,← equal S ze H le_rfl] at old
      refine ⟨old.1.trans ?_,?_⟩
      · rw [pow_succ,mul_assoc];exact Nat.mul_le_mul_left _ h₁
      have inc : debt S z (H+1)=debt S z H + if thin S z H then 1 else 0 := by
        unfold debt
        rw [Finset.range_add_one,Finset.filter_insert]
        split <;> simp_all only [Finset.card_insert_of_notMem (by simp : H ∉ (Finset.range H).filter (thin S z)),Nat.add_zero]
      have cost : 2^(if thin S z H then 1 else 0)*(node S z H).card^2≤4*(node S z (H+1)).card^2 := by
        split
        · rename_i t
          unfold thin at t
          nlinarith [Nat.pow_le_pow_left t 2]
        · nlinarith [Nat.pow_le_pow_left h₁ 2]
      rw [inc,pow_add,pow_succ 4 H,mul_right_comm]
      apply (Nat.mul_le_mul_right _ old.2).trans
      rw [mul_assoc,mul_assoc,mul_comm ((node S z H).card^2)]
      exact Nat.mul_le_mul_left _ cost
    · rw [agree S ze i (by omega),equal S ze i (by omega)]
      exact prev i (by omega)

#print axioms branch
end IslandPortBranch
