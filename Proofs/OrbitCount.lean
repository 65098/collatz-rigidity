import Proofs.OrbitWindows

namespace OrbitCount
open OrbitBoundary OrbitWindows GateTest PrimitiveRoots FloorUnion CrossScale WordCover Classical

private theorem flat (n : Nat) : tally (fun _ => True) n=n := by
  unfold tally
  induction n with
  | zero => rfl
  | succ n ih => rw [OddCharge.bill,ih];simp [bit]

theorem count (bad : ∃ x, 0<x ∧ ¬Converges x) :
    ∃ H, ∀ h≥H, ∀ D, 10*D+2≤h →
      D+1 ≤ tally (fun t => 2^h≤4*t ∧ Boundary t) (2*2^h) := by
  obtain ⟨L,b⟩ := OrbitBoundary.shell bad
  refine ⟨5*L+10,?_⟩
  intro h hh D hd
  let N := 2^(h-8*D)
  have big : 4*3^D≤N := by
    apply Nat.le_trans (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (by decide : 3≤2^2) D))
    rw [← Nat.pow_mul,show (4:Nat)=2^2 by decide,← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have eq : 2^(8*D)*N=2^h := by
    unfold N
    rw [← Nat.pow_add,Nat.add_sub_of_le (by omega)]
  obtain ⟨x,y,lo,lt,hi,gap,u,v,c,f⟩ := b (h-8*D) (by omega)
  rw [← flat (D+1),← Nat.one_mul (tally _ (2*2^h))]
  apply sumCover _ _ (fun t p => Zone x D p t)
  · intro p l _
    obtain ⟨t,r,w,q,z⟩ := place (D:=D) (p:=p) (by omega) big lo lt hi gap u v c f
    rw [eq] at r w
    exact ⟨t,r,⟨w,q⟩,z⟩
  · intro t _ _
    apply cover _ (fun _ p => Zone x D p t)
    · exact fun _ _ p => ⟨0,by decide,p⟩
    · intro _ _ i a j g r w
      exact OrbitWindows.unique (Nat.le_trans big lo) (by omega) (by omega) r w

theorem separated (bad : ∃ x, 0<x ∧ ¬Converges x) :
    ∃ H, ∀ h≥H, ∀ D, 10*D+2≤h →
      D+1 ≤ tally (fun t => 2^h≤4*t ∧ ∀ i j, run t i≠run (t+1) j) (2*2^h) := by
  obtain ⟨H,b⟩ := count bad
  refine ⟨H,?_⟩
  intro h hh D hd
  apply Nat.le_trans (b h hh D hd)
  unfold tally
  apply HubVariance.mono
  intro t _
  by_cases p : 2^h≤4*t ∧ Boundary t
  · have q := OrbitBoundary.disjoint p.2.1 p.2.2
    simp [bit,p,p.1,p.2,q]
  · simp [bit,p]

/-- Adjacent windows meet at the excluded upper endpoint. -/
theorem quadratic (bad : ∃ x, 0<x ∧ ¬Converges x) :
    ∃ H, ∀ D≥H, D*D ≤ tally Boundary (2^(13*D)) := by
  obtain ⟨H,w⟩ := count bad
  refine ⟨H,?_⟩
  intro D hd
  have step (i : Nat) :
      tally Boundary (2^(10*D+3*i)) + D ≤ tally Boundary (2^(10*D+3*(i+1))) := by
    let h := 10*D+2+3*i
    let P := fun t => 2^h≤4*t ∧ Boundary t
    have b : D+1 ≤ tally P (2*2^h) := w h (by unfold h;omega) D (by unfold h;omega)
    have top : 2^(10*D+3*(i+1))=2*2^h := by
      rw [show 10*D+3*(i+1)=h+1 by unfold h;omega,Nat.pow_succ']
    have base : 2^h=4*2^(10*D+3*i) := by
      rw [show h=2+(10*D+3*i) by unfold h;omega,Nat.pow_add]
    let L := 2^(10*D+3*i)
    have cut (n : Nat) :
        tally Boundary L + tally P (L+n) ≤ tally Boundary (L+n) := by
      induction n with
      | zero =>
        have zero : tally P L ≤ 0 := by
          apply FloorUnion.cover _ (fun _ _ => False)
          · intro t l f
            have q := f.1
            change 2^h=4*L at base
            omega
          · exact fun _ _ _ _ _ _ f => False.elim f
        simp [Nat.eq_zero_of_le_zero zero]
      | succ n ih =>
        rw [Nat.add_succ L n]
        change tally Boundary L + (tally P (L+n) + bit (P (L+n))) ≤
          tally Boundary (L+n) + bit (Boundary (L+n))
        rw [← Nat.add_assoc]
        apply Nat.add_le_add ih
        by_cases v : P (L+n)
        · simp [bit,v,v.2]
        · simp [bit,v]
    have le : L≤2*2^h := by change 2^h=4*L at base;omega
    have q := cut (2*2^h-L)
    rw [Nat.add_sub_of_le le] at q
    rw [top]
    exact Nat.le_trans (Nat.add_le_add_left (Nat.le_of_succ_le b) _) q
  have aux (i : Nat) : i*D ≤ tally Boundary (2^(10*D+3*i)) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.succ_mul]
      exact Nat.le_trans (Nat.add_le_add_right ih D) (step i)
  simpa only [show 10*D+3*D=13*D by omega] using aux D

theorem quadraticSeparated (bad : ∃ x, 0<x ∧ ¬Converges x) :
    ∃ H, ∀ D≥H, D*D ≤ tally (fun t => 0<t ∧ ∀ i j, run t i≠run (t+1) j) (2^(13*D)) := by
  obtain ⟨H,p⟩ := quadratic bad
  refine ⟨H,?_⟩
  intro D hd
  apply Nat.le_trans (p D hd)
  unfold tally
  apply HubVariance.mono
  intro t _
  by_cases b : Boundary t
  · have l : 0<t := Nat.pos_of_ne_zero fun z => b.2 ⟨0,by rw [z];rfl⟩
    have q := OrbitBoundary.disjoint b.1 b.2
    simp [bit,b,l,q]
  · simp [bit,b]

end OrbitCount
