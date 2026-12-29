import IslandCopyCount

namespace ClockSpread
open CrossScale PrimitiveRoots IslandCopyCount

def gap (x y : Nat) := (x-y)+(y-x)

def Close (H y : Nat) := ∃ i≤H, ∃ j≤H, i≠j ∧
  gap (run y i) (run (y+1) j) < 2^(H-max i j)

private theorem digit {a b m n : Nat} (u : a<n) (v : b<m) : a*m+b<n*m := by
  have t := Nat.mul_le_mul_right m u
  rw [Nat.succ_mul] at t
  omega

/-- The low H bits encode the distance and the input residue.
The high digits encode the two clocks and the sign of the difference. -/
private def Code (H n y : Nat) := ∃ i j s g, i≤H ∧ j≤H ∧ i≠j ∧ s<2 ∧
  ((s=0 ∧ run y i=run (y+1) j+g) ∨ (s=1 ∧ run (y+1) j=run y i+g)) ∧
  g*2^(max i j)+y%2^(max i j)<2^H ∧
  n=((i*(H+1)+j)*2+s)*2^H+(g*2^(max i j)+y%2^(max i j))

private theorem inject {H n y z : Nat} (p : Code H n y) (q : Code H n z) : y=z := by
  obtain ⟨i,j,s,g,a,b,w,c,h,l,u⟩ := p
  obtain ⟨i',j',s',g',_,b',_,c',h',l',v⟩ := q
  obtain ⟨t,r⟩ := pack l l' (u.symm.trans v)
  obtain ⟨f,rfl⟩ := pack c c' t
  obtain ⟨rfl,rfl⟩ := pack (Nat.lt_succ_of_le b) (Nat.lt_succ_of_le b') f
  obtain ⟨rfl,e⟩ := pack (Nat.mod_lt y (Nat.two_pow_pos _))
    (Nat.mod_lt z (Nat.two_pow_pos _)) r
  have A := Nat.le_max_left i j
  have B := Nat.le_max_right i j
  rcases Nat.lt_trichotomy y z with t|t|t
  · exact False.elim (w (clocksAt t e A B (by omega)))
  · exact t
  exact False.elim (w (clocksAt t e.symm A B (by omega)))

theorem count (H N : Nat) : tally (Close H) N ≤ ((H+1)*(H+1)*2)*2^H := by
  apply FloorUnion.cover _ (Code H)
  · rintro y _ ⟨i,a,j,b,w,l⟩
    let g := gap (run y i) (run (y+1) j)
    obtain ⟨s,c,h⟩ : ∃ s<2,
        ((s=0 ∧ run y i=run (y+1) j+g) ∨ (s=1 ∧ run (y+1) j=run y i+g)) := by
      unfold g gap
      by_cases d : run (y+1) j ≤ run y i
      · exact ⟨0,by decide,Or.inl ⟨rfl,by omega⟩⟩
      exact ⟨1,by decide,Or.inr ⟨rfl,by omega⟩⟩
    have low := digit l (Nat.mod_lt y (Nat.two_pow_pos (max i j)))
    rw [← Nat.pow_add, Nat.sub_add_cancel (Nat.max_le.mpr ⟨a,b⟩)] at low
    have high := digit (digit (Nat.lt_succ_of_le a) (Nat.lt_succ_of_le b)) c
    exact ⟨_,digit high low,i,j,s,g,a,b,w,c,h,low,rfl⟩
  exact fun _ _ _ _ _ _ p q => inject p q

end ClockSpread
