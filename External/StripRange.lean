-- Lean 4.30.0-rc2. Absolute clock/bit room for the entire moving slab.
import StripJoint
namespace StripRange
open StripClock StripNoise IslandLadderLog StripScale StripJoint StripSlab
open StripExtensions StripRoom Classical
noncomputable section

theorem small {h : ℕ} (l : 2^128≤h) : 500*span h+500*step h+500≤h := by
  let q := h.log2+1
  let b := ((h+1)*q).sqrt+1
  have m : 128≤h.log2 := (Nat.le_log2 (by omega : h≠0)).mpr l
  have u : 2^40*q^3≤h := (StripSpan.cubic _ m).trans (Nat.log2_self_le (by omega))
  have j : 1≤q := by unfold q;omega
  have v : q≤q^3 := by simpa using Nat.pow_le_pow_right j (by decide : 1≤3)
  have p : 1≤(h+1)*q := Nat.mul_pos (by omega) j
  have t : 1≤((h+1)*q).sqrt := Nat.sqrt_le_sqrt p
  have r : b^2≤4*((h+1)*q) := by
    have g := Nat.sqrt_le' ((h+1)*q)
    have f := Nat.pow_le_pow_left (by unfold b;omega : b≤2*((h+1)*q).sqrt) 2
    rw [mul_pow] at f;omega
  have bnd : (300000*q*b)^2≤h^2 := by
    calc
      _ ≤ (300000*q)^2*(4*((h+1)*q)) := by rw [mul_pow];exact Nat.mul_le_mul_left _ r
      _ = 360000000000*q^3*(h+1) := by ring
      _ ≤ 2^40*q^3*h := by
        rw [mul_right_comm,mul_right_comm (2^40)]
        exact Nat.mul_le_mul_right _ (by omega)
      _ ≤ h^2 := by rw [pow_two];exact Nat.mul_le_mul_right _ u
  have e : 300000*q*b≤h := by
    by_contra! w
    exact bnd.not_gt (Nat.pow_lt_pow_left w (by decide : (2:ℕ)≠0))
  change 500*(10*(8*q*(7*b))+7)+500*(32768*q)+500≤h
  have c : 2^40*q≤h := (Nat.mul_le_mul_left _ v).trans u
  exact (by linarith only [e,c,l])


theorem bounds {h i g r x X : ℕ} (p : 6144≤h.log2) (u : Joint h i g r x X) :
    0< i ∧ size h g≤h/8 ∧ i+size h g+1+h/8<h ∧
      (i+h/8)*2^(h/8+h/8+1)+1<2^i := by
  have l := high p
  have v := small l
  obtain ⟨_,a,c,_,o,q,_,_,_,b⟩ := u
  have m := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt b)
  obtain ⟨t,e⟩ := Finset.card_pos.mp m
  have z := (Finset.mem_filter.mp (Finset.mem_inter.mp e).1).2
  have y := (Finset.mem_filter.mp (Finset.mem_filter.mp z).1).2
  have w := (lifts q t).1
  have j : i≤6*(h/8+step h) := by
    rcases o with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact short l (fun e => y.1.2 (.inl e)) w
    rw [Nat.add_right_comm] at w
    exact short l (fun e => y.1.2 (.inr e)) w
  have ah : 128*base h≤h := by
    change 2^7*2^(3*h.log2/8)≤h
    rw [← pow_add]
    exact (Nat.pow_le_pow_right (by decide) (by omega : 7+3*h.log2/8≤h.log2)).trans
      (Nat.log2_self_le (by omega))
  unfold size
  refine ⟨by omega,by omega,by omega,?_⟩
  have n := Nat.lt_log2_self (n:=h)
  have m1 : i+h/8≤2^(h.log2+1) := by omega
  have t1 : 2^(h.log2+1)*2^(h/8+h/8+1)≤2^(i-1) := by
    rw [← pow_add]
    unfold step at v j
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have z1 := (Nat.mul_le_mul_right _ m1).trans t1
  have zz : 2^i=2^(i-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
  have yy : 2≤2^(i-1) := by
    simpa using (Nat.pow_le_pow_right (by decide : 0<2) (by omega : 1≤ i-1))
  omega
#print axioms bounds
end
end StripRange
