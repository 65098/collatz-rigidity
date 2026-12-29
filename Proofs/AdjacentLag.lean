import DeepFork
import PrimitiveRoots

namespace AdjacentLag
open CrossScale Clock24 PrimitiveRoots

def Meet (x i : Nat) := run x i = run (x+1) (i+1)
def First (x i : Nat) := Meet x i ∧ ∀ j<i, ¬Meet x j

theorem byTime {x i : Nat} : (∃ j≤i, Meet x j) ↔ Meet x i := by
  refine ⟨?_,fun h => ⟨i,Nat.le_refl _,h⟩⟩
  rintro ⟨j,l,h⟩
  have e := congrArg (fun z => run z (i-j)) h
  change run (run x j) _ = run (run (x+1) (j+1)) _ at e
  rw [← shifted,← shifted,Nat.add_sub_of_le l,show j+1+(i-j)=i+1 by omega] at e
  exact e

private theorem shift {x i m : Nat} (p : Meet x i)
    (q : Meet (x+2^(i+1)*m) i) : m=0 := by
  unfold Meet at p q
  have step : 2^(i+1)*m=2^i*(2*m) := by rw [Nat.pow_succ,Nat.mul_assoc]
  rw [Nat.add_right_comm x _ 1, (DeepFork.shadow (x+1) m (i+1)).2,
      step, (DeepFork.shadow x (2*m) i).2, p, ← Nat.mul_assoc] at q
  by_cases h : m=0
  · exact h
  have e := Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero h) (Nat.add_left_cancel q)
  have odd (n : Nat) : 3^n%2=1 := by
    induction n with
    | zero => decide
    | succ n ih => rw [Nat.pow_succ];omega
  have := odd (odds (x+1) (i+1))
  omega

/-- A period shift adds an even multiple of a power of three on the
first orbit and an odd multiple on the second, per unit shift. -/
theorem unique {x y i : Nat} (p : Meet x i) (q : Meet y i)
    (e : x%2^(i+1)=y%2^(i+1)) : x=y := by
  have ordered {a b : Nat} (u : Meet a i) (v : Meet b i)
      (r : a%2^(i+1)=b%2^(i+1)) (l : a≤b) : a=b := by
    let D := 2^(i+1)
    have s := Nat.mod_add_div a D
    have t := Nat.mod_add_div b D
    change a%D=b%D at r
    have g : a+D*(b/D-a/D)=b := by rw [Nat.mul_sub];omega
    have z := shift (m:=b/D-a/D) u (by rw [show 2^(i+1)=D from rfl,g];exact v)
    simpa [z] using g
  rcases Nat.le_total x y with l|l
  · exact ordered p q e l
  · exact (ordered q p e.symm l).symm

theorem interval (L N i : Nat) (P : Nat → Prop)
    (h : ∀ x, P x → Meet x i) : tally (fun k => P (L+k)) N ≤ 2^(i+1) := by
  apply FloorUnion.cover _ (fun r k => P (L+k) ∧ (L+k)%2^(i+1)=r)
  · exact fun k _ p => ⟨_,Nat.mod_lt _ (Nat.two_pow_pos _),p,rfl⟩
  · rintro r _ k _ l _ ⟨p,b⟩ ⟨q,c⟩
    exact Nat.add_left_cancel (unique (h _ p) (h _ q) (b.trans c.symm))

theorem evenInterval (L N i : Nat) (P : Nat → Prop) (h : ∀ x, P x → Meet x i) :
    tally (fun k => (L+k)%2=0 ∧ P (L+k)) N ≤ 2^i := by
  apply FloorUnion.cover _ (fun r k => P (L+k) ∧ (L+k)%2^(i+1)=2*r)
  · rintro k _ ⟨ev,p⟩
    have b := Nat.mod_lt (L+k) (Nat.two_pow_pos (i+1))
    have e := Nat.mod_mod_of_dvd (L+k)
      (show 2 ∣ 2^(i+1) from ⟨2^i,by rw [Nat.pow_succ,Nat.mul_comm]⟩)
    rw [ev] at e
    rw [Nat.pow_succ] at b e
    refine ⟨((L+k)%(2^i*2))/2,by omega,p,?_⟩
    rw [Nat.pow_succ];omega
  · rintro r _ k _ l _ ⟨p,b⟩ ⟨q,c⟩
    exact Nat.add_left_cancel (unique (h _ p) (h _ q) (b.trans c.symm))

theorem count (L N i : Nat) :
    tally (fun k => Meet (L+k) i) N ≤ 2^(i+1) ∧
    tally (fun k => (L+k)%2=0 ∧ Meet (L+k) i) N ≤ 2^i :=
  ⟨interval L N i (fun x => Meet x i) (fun _ h => h),
    evenInterval L N i (fun x => Meet x i) (fun _ h => h)⟩

theorem firstCount (L N i : Nat) :
    tally (fun k => First (L+k) i) N ≤ 2^(i+1) ∧
    tally (fun k => (L+k)%2=0 ∧ First (L+k) i) N ≤ 2^i :=
  ⟨interval L N i (fun x => First x i) (fun _ h => h.1),
    evenInterval L N i (fun x => First x i) (fun _ h => h.1)⟩

end AdjacentLag
