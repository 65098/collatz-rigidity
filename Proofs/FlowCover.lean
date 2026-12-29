import FloorTernary

namespace FlowCover
open FloorTernary

-- A cell is specified by depth and a representative, not necessarily reduced.
abbrev Cell := Nat × Nat
def tree (J : Nat) : List Cell → Nat → Nat → Nat
  | [], _, _ => 0
  | (i,a)::l, j, r =>
    (if a%3^j=r then 3^(J-i) else 0) + tree J l j r

theorem digit (a j r : Nat) (p : r<3^j) :
    a%3^j=r ↔ a%3^(j+1)=r ∨ a%3^(j+1)=r+3^j ∨ a%3^(j+1)=r+3^j+3^j := by
  have t := Nat.mod_lt a (Nat.pow_pos (by decide : 0<3) : 0<3^(j+1))
  have e := Nat.mod_mod_of_dvd a (show 3^j ∣ 3^(j+1) from ⟨3,Nat.pow_succ _ _⟩)
  let b := a%3^(j+1)
  change b%3^j=a%3^j at e
  change b<3^(j+1) at t
  rw [Nat.pow_succ] at t
  change a%3^j=r ↔ b=r ∨ b=r+3^j ∨ b=r+3^j+3^j
  by_cases h : b<3^j
  · rw [Nat.mod_eq_of_lt h] at e;omega
  by_cases l : b<3^j+3^j
  · have v : b%3^j=b-3^j := by
      calc
        _ = (b-3^j+3^j)%3^j := by rw [Nat.sub_add_cancel (by omega : 3^j≤b)]
        _ = _ := by rw [Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
    omega
  have v : b%3^j=b-3^j-3^j := by
    calc
      _ = (b-3^j-3^j+3^j+3^j)%3^j := by
        rw [Nat.sub_add_cancel (by omega : 3^j≤b-3^j),Nat.sub_add_cancel (by omega : 3^j≤b)]
      _ = _ := by rw [Nat.add_mod_right,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  omega

theorem conserve (J : Nat) (l : List Cell) (j r : Nat) (p : r<3^j) :
    tree J l j r=tree J l (j+1) r + tree J l (j+1) (r+3^j) +
      tree J l (j+1) (r+3^j+3^j) := by
  induction l with
  | nil => rfl
  | cons u l ih =>
    obtain ⟨i,a⟩ := u
    simp only [tree, digit a j r p]
    split <;> split <;> split <;> split <;> omega

theorem flow (J : Nat) (l : List Cell) (p : l≠[]) : Flow (tree J l) J := by
  refine ⟨?_,fun j _ r h => conserve J l j r h⟩
  cases l with
  | nil => contradiction
  | cons u l =>
    obtain ⟨i,a⟩ := u
    simp only [tree,Nat.pow_zero,Nat.mod_one,if_pos rfl]
    exact Nat.add_pos_left (Nat.pow_pos (by decide)) _

def Covered (J : Nat) (l : List Cell) (x : Nat) :=
  ∃ i a, (i,a) ∈ l ∧ i≤J ∧ x%3^i=a%3^i

theorem cellMass (J i a : Nat) (l : List Cell) (p : (i,a) ∈ l) :
    3^(J-i) ≤ tree J l i (a%3^i) := by
  induction l with
  | nil => simp at p
  | cons u l ih =>
    rcases List.mem_cons.mp p with e|e
    · subst u
      rw [tree,if_pos rfl]
      omega
    · obtain ⟨b,r⟩ := u
      rw [tree]
      exact Nat.le_trans (ih e) (Nat.le_add_left _ _)

theorem hot {K J x : Nat} {l : List Cell} (p : K*tree J l 0 0 < 3^J)
    (h : Covered J l x) : Hot (tree J l) K J x := by
  obtain ⟨i,a,m,b,e⟩ := h
  refine ⟨i,b,?_⟩
  rw [e]
  have q := Nat.mul_le_mul_left (3^i) (cellMass J i a l m)
  rw [← Nat.pow_add,Nat.add_sub_of_le b] at q
  exact Nat.lt_of_lt_of_le p q

open WordClasses CentralSupport FoldShell WordCover CrossScale FloorBand FloorUnion
open Classical

-- A cover of all sources of uncertified central keys forces the screened mass to vanish.
theorem zeroScreen (c d J M H : Nat) (l : List Cell)
    (cheap : 48*c*tree J l 0 0 < 3^J)
    (cover : ∀ i<2^d, Test (radius d (steps c)) (9*steps c) M (2^d+i) →
      cost d (Clock24.odds (2^d+i) d) ≤ 2*c*d →
      ¬HeightGain.Safe H (run (2^d+i) d) → Covered J l (2^d+i)) :
    screen (tree J l) c d J M H = 0 := by
  unfold screen CentralSupport.weight
  generalize keys d (2^d) (2^d) = ks
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    rw [total,ih,Nat.add_zero]
    dsimp only
    split
    · rename_i p
      obtain ⟨a,i,b,t,no,e⟩ := p
      subst k
      have safe : HeightGain.Safe H (run (2^d+i) d) := by
        apply Classical.byContradiction
        intro h
        exact no (hot cheap (cover i b t a h))
      simp [key,miss,safe]
    · simp

end FlowCover
