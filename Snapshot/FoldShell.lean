import ExitSieve
namespace FoldShell
open CrossScale HeightGain OddCharge ExitSieve
open Classical
noncomputable def miss (H x : Nat) : Nat := if Safe H x then 0 else 1
noncomputable def live (x : Nat) : Nat := if ∃ j, run x j=1 then 0 else 1
noncomputable def anchor (m i : Nat) : Nat :=
  if Safe (288*m) (32*(8*m+i)+4) then 1 else 0
def sum (f : Nat → Nat) (a n : Nat) := bill (fun i => f (a+i)) n
theorem join (f : Nat → Nat) (a n k : Nat) :
    sum f a (n+k) = sum f a n + sum f (a+n) k := by
  induction k with
  | zero => simp [sum,bill]
  | succ k ih =>
    unfold sum at *
    rw [← Nat.add_assoc n k 1,bill,ih,bill,Nat.add_assoc a n k,Nat.add_assoc]

theorem halve (m k : Nat) (p : k ≤ 48*m) :
    sum (miss (288*m)) (192*m) (2*k) =
    sum (miss (288*m)) (96*m) k + k := by
  induction k with
  | zero => simp [sum,bill]
  | succ k ih =>
    have e : Safe (288*m) (192*m+2*k) ↔ Safe (288*m) (96*m+k) := by
      rw [step _ _ (by omega),show T (192*m+2*k)=96*m+k by unfold T;split <;> omega]
      exact and_iff_right (by omega)
    have o : ¬Safe (288*m) (192*m+(2*k+1)) := by
      intro s
      have h := ((step _ _ (by omega)).mp ((step _ _ (by omega)).mp s).2).1
      unfold T at h
      split at h <;> omega
    have v := ih (by omega)
    unfold sum at *
    rw [Nat.mul_succ,bill,bill,v,bill]
    simp only [miss,e,if_neg o]
    omega

theorem fold (m : Nat) :
    sum (miss (288*m)) (144*m) (144*m) =
    sum (miss (288*m)) (96*m) (96*m) + 48*m := by
  rw [show 144*m = 48*m+96*m by omega,join,show 48*m+96*m=144*m by omega,
    show 144*m+48*m=192*m by omega,show 96*m=2*(48*m) by omega,
    halve m (48*m) (by omega),show 2*(48*m)=48*m+48*m by omega]
  have j := join (miss (288*m)) (96*m) (48*m) (48*m)
  rw [show 96*m+48*m=144*m by omega] at j
  rw [show 48*m+48*m=96*m by omega] at *
  omega

theorem dom (H x : Nat) : live x ≤ miss H x := by
  unfold live miss
  split <;> split <;> first | omega | (rename_i a b; exact False.elim (a (let ⟨j,h,_⟩ := b; ⟨j,h⟩)))

theorem basic (H a n : Nat) : sum live a n ≤ sum (miss H) a n := by
  unfold sum
  induction n with
  | zero => simp [bill]
  | succ n ih => rw [bill,bill];exact Nat.add_le_add ih (dom _ _)

theorem extra (m i : Nat) (h : i<m) :
    live (128*m+16*i+3) + anchor m i ≤ miss (288*m) (128*m+16*i+3) := by
  unfold anchor
  split
  · rename_i s
    let u := 8*m+i
    have b := bands m u (by unfold u;omega) (by unfold u;omega)
    have e : T (32*u+6) = 128*m+16*i+3 := by unfold T u;split <;> omega
    have no : ¬ Safe (288*m) (128*m+16*i+3) :=
      fun p => b.2.2.2.2.1 (back _ _ (by unfold u;omega) (e.symm ▸ p))
    have q := front _ _ (by omega) (b.2.2.2.2.2.2 s).1
    rw [e] at q
    obtain ⟨j,f,_⟩ := q
    simp [live,miss,no,show ∃ j, run (128*m+16*i+3) j=1 from ⟨j,f⟩]
  · simpa using dom (288*m) (128*m+16*i+3)

theorem blocks (m k : Nat) (p : k ≤ m) :
    sum live (128*m) (16*k) + bill (anchor m) k ≤
    sum (miss (288*m)) (128*m) (16*k) := by
  induction k with
  | zero => simp [sum,bill]
  | succ k ih =>
    have v := ih (by omega)
    have b := basic (288*m) (128*m+16*k) 3
    have c := basic (288*m) (128*m+16*k+4) 12
    have d := extra m k (by omega)
    rw [Nat.mul_succ,join,join (miss _),bill,show 16=4+12 by decide] -- split last block
    generalize 128*m+ (4+12)*k = a at *
    rw [join live a,join (miss _) a]
    unfold sum at *
    have eq4 (f : Nat → Nat) : bill f 4 = bill f 3 + f 3 := rfl
    rw [eq4,eq4,show 4+12=16 by decide]
    omega
theorem permanent (m : Nat) :
    sum live (96*m) (96*m) + 48*m + bill (anchor m) m ≤
    sum (miss (288*m)) (144*m) (144*m) := by
  have d (f : Nat → Nat) : sum f (96*m) (96*m) =
      sum f (96*m) (32*m) + sum f (128*m) (16*m) + sum f (144*m) (48*m) := by
    have a := join f (96*m) (48*m) (48*m)
    have b := join f (96*m) (32*m) (16*m)
    rw [show 48*m+48*m=96*m by omega,show 96*m+48*m=144*m by omega] at a
    rw [show 32*m+16*m=48*m by omega,show 96*m+32*m=128*m by omega] at b
    rw [a,b]
  rw [fold,d live,d (miss _)]
  have := blocks m m (by omega)
  have := basic (288*m) (96*m) (32*m)
  have := basic (288*m) (144*m) (48*m)
  omega
#print axioms fold
#print axioms permanent
end FoldShell
