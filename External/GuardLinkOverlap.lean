-- Lean 4.30.0-rc2. Occupancy of a double landing join including all fixed residues.
import GuardLinkClock
namespace GuardLinkOverlap
open GuardLinkScale GuardLinkClock GuardDualTable GuardDualStrip GuardDualOrder GuardDualSlope
open ForestLateTable Finset Classical StripTriStamp
noncomputable section
variable {n : ℕ} {S U : Finset ℕ} {F G : ℕ → Data n} {A B : Anchor n}
def both (S U : Finset ℕ) (F G : ℕ → Data n) (A B : Anchor n) :=
  GuardLinkScale.join S U F G A ∩ GuardLinkScale.join S U F G B
theorem span (f : Kept S F) (g : Kept U G) {i k}
    (u : i∈both S U F G A B) (v : k∈both S U F G A B)
    (a : ∀ r∈both S U F G A B,low (F i.1)≤low (F r.1))
    (b : ∀ r∈both S U F G A B,low (F r.1)≤low (F k.1))
    (j : Col n) (c : Bool) :
    ((both S U F G A B).card-1)*radix n ≤ sep (F i.1) (F k.1) j c := by
  let T := both S U F G A B
  let y := fun r : ℕ × ℕ => out (F r.1) j c
  let idx := fun r => (y r-y i)/radix n
  have p : 0<radix n := Nat.two_pow_pos _
  have J {r} (w : r∈T) := (mem_inter.mp w).1
  have L {r} (w : r∈T) := (GuardLinkScale.mem (J w)).1
  have cmp {r s} (w : r∈T) (x : s∈T) (e : low (F r.1)≤low (F s.1)) : y r≤y s := by
    apply le_of_not_gt
    intro h
    exact e.not_gt ((GuardLinkScale.mono f.1.1 (L x) (L w) j c).mpr h)
  have step {r s} (w : r∈T) (x : s∈T) (e : low (F r.1)<low (F s.1)) :
      idx r < idx s := by
    have m : radix n≤y s-y r := spacing f (L w) (L x) e j c
    have l := cmp u w (a r w)
    apply (Nat.le_div_iff_mul_le p).mpr
    change ((y r-y i)/radix n+1)*radix n≤_
    rw [add_mul,one_mul]
    have := Nat.div_mul_le_self (y r-y i) (radix n)
    omega
  have h : T.card ≤ idx k+1 := by
    rw [← card_range (idx k+1)]
    apply card_le_card_of_injOn idx
    · intro r w
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.sub_le_sub_right
        (cmp w v (b r w)) _)))
    intro r w s x e
    rcases lt_trichotomy (low (F r.1)) (low (F s.1)) with t|t|t
    · exact ((step w x t).ne e).elim
    · exact GuardLinkScale.inject f.1.1 g.1.1 (J w) (J x) t
    exact ((step x w t).ne e.symm).elim
  apply (Nat.le_div_iff_mul_le p).mp
  change T.card-1 ≤ idx k
  omega
theorem density (f : Kept S F) (g : Kept U G) (A B : Anchor n)
    (h : 1<(both S U F G A B).card) :
    ∃ k∈both S U F G A B, Equal (F k.1) (G k.2) A B ∨
      ((both S U F G A B).card-1)*radix n ≤ 8*3^delta (F k.1) (G k.2) A B+1 := by
  let T := both S U F G A B
  have t : T.Nonempty := card_pos.mp ((by decide : 0<1).trans h)
  obtain ⟨i,u,a⟩ := exists_min_image T (fun r => low (F r.1)) t
  obtain ⟨k,v,b⟩ := exists_max_image T (fun r => low (F r.1)) t
  have e : low (F i.1)<low (F k.1) := by
    by_contra! l
    have z : ∀ r∈T,r=i := by
      intro r w
      exact GuardLinkScale.inject f.1.1 g.1.1 (mem_inter.mp w).1 (mem_inter.mp u).1
        (le_antisymm ((b r w).trans l) (a r w))
    exact h.not_ge (card_le_one.mpr (fun r w s x => (z r w).trans (z s x).symm))
  refine ⟨k,v,or_iff_not_imp_right.mpr (fun m => ?_)⟩
  have y := lt_of_not_ge m
  exact GuardLinkClock.rigid f g (mem_inter.mp u).1 (mem_inter.mp v).1 e
    (GuardLinkScale.mem (mem_inter.mp u).2).2.2 (GuardLinkScale.mem (mem_inter.mp v).2).2.2
    (lt_min (y.trans_le (span f g u v a b _ _)) (y.trans_le (span f g u v a b _ _)))
theorem threshold {d : ℕ} (l : d≤3*(n+2).log2) : 8*3^d+1<radix n := by
  have m : 3^d≤(n+2)^6 := by
    apply (Nat.pow_le_pow_right (by decide : 0<3) l).trans
    rw [show 3*(n+2).log2=((n+2).log2)*3 by ring]
    apply (Nat.pow_le_pow_left (by decide : 3≤2^2) _).trans
    rw [← pow_mul,show 2*((n+2).log2*3)=(n+2).log2*6 by omega,pow_mul]
    exact Nat.pow_le_pow_left (Nat.log2_self_le (by omega)) _
  have z : 6*(n+2)^6<2^StripGateClock.gap ((n+2)^6) := Nat.lt_log2_self
  unfold radix
  rw [pow_add]
  omega
#print axioms density
#print axioms threshold
end
end GuardLinkOverlap
