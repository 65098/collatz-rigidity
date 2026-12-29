-- Lean 4.30.0-rc2. Real first landings, asynchronous and unequal odd counts.
import IslandPortRatioRate
namespace IslandPortRatioTwin
open IslandPortRatioWalk IslandPortRatioPhase IslandPortRatioCover StripGatePixel
open StripGateDual StripGateClock FloorVisits GateTest OddCharge CrossScale Clock24 Finset Classical
noncomputable section
def listAt (b w Q : ℕ) := mask (2^(w-5)) (b+4-w) Q
theorem fit {h b w x i z : ℕ} (u : valid h b w) (p : 2^h≤x)
    (f : Landing (2^b) x z i) :
    2^(b+4-w)*2^(w-5)≤z ∧ z≤2^(b+4-w)*(2*2^(w-5)) ∨ w<5 := by
  by_cases l : w<5
  · exact .inr l
  have r : 0 < i := by
    by_contra! v
    have c := f.1.trans_le f.2.1
    rw [Nat.eq_zero_of_le_zero v,run] at c
    exact (Nat.pow_lt_pow_right (by decide : 1<2) (by unfold valid at u;omega : b<h)).not_ge (p.trans c)
  have t := IslandPortGateDest.highSide f r
  have e : b+4-w+(w-5)=b-1 := by unfold valid span at u;omega
  have a : 2^(b-1)*2=2^b := by rw [← pow_succ,Nat.sub_add_cancel (by unfold valid at u;omega : 1≤b)]
  left
  constructor
  · rw [← pow_add,e];omega
  rw [mul_left_comm,← pow_add,e];have := f.2.1;omega

theorem precision {h b w x i z : ℕ} (u : valid h b w) (p : 2^h≤x)
    (f : Landing (2^b) x z i) :
    6*(3^odds x i*2^(h+1-w))≤2^i*2^(b+4-w) := by
  have g : 3^odds x i*2^h≤2^i*2^b :=
    (Nat.mul_le_mul_left _ p).trans ((ordered x i).trans
      (Nat.mul_le_mul_left _ (f.1.trans_le f.2.1)))
  apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos w)
  rw [mul_assoc 6,mul_assoc (3^_),← pow_add,Nat.sub_add_cancel
    (by unfold valid span at u;omega : w≤h+1),mul_assoc (2^i),← pow_add,
    Nat.sub_add_cancel (by unfold valid span at u;omega : w≤b+4),pow_succ,pow_add 2 b]
  nlinarith only [g,Nat.zero_le (2^i*2^b)]

theorem oriented {h b w Q x y i j z v q : ℕ} (u : valid h b w) (r : 7≤w)
    (a : 2^h≤x) (c : 2^h≤y) (f : Landing (2^b) x z i) (g : Landing (2^b) y v j)
    (l : q≤Q) (e : odds y j=odds x i+q)
    (p : phase h w z i (odds x i)≤phase h w v j (odds y j)+2)
    (t : phase h w v j (odds y j)≤phase h w z i (odds x i)+2)
    (ne : ¬(Converges z ↔ Converges v)) : z∈listAt b w Q ∨ v∈listAt b w Q := by
  rw [e] at p t
  obtain ⟨m,n⟩ := phaseClose p t (precision u a f)
  obtain ⟨a1,a2⟩ := (fit u a f).resolve_right (by omega)
  obtain ⟨b1,b2⟩ := (fit u c g).resolve_right (by omega)
  have k : 4≤2^(w-5) := (show 4=2^2 by decide).le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  exact cover k a1 a2 b1 b2 l (transfer k a1 a2 b1 b2 m n) ne

theorem realPair {h b w Q x i j z v : ℕ} (u : valid h b w) (r : 7≤w) (a : x∈both h)
    (f : Landing (2^b) x z i) (g : Landing (2^b) (x+1) v j)
    (l : odds x i ≤ odds (x+1) j+Q) (t : odds (x+1) j≤odds x i+Q) :
    z∈listAt b w Q ∨ v∈listAt b w Q := by
  obtain ⟨p0,p,i',j',z',v',s,d,y⟩ := pair a u
  obtain ⟨rfl,rfl⟩ := InverseExit.lowUnique s f
  obtain ⟨rfl,rfl⟩ := InverseExit.lowUnique d g
  obtain ⟨l0,l1,c,k,rfl,rfl⟩ := y
  have b0 := (mem_filter.mp (edgeOf (mem_filter.mp a).1)).2.1
  have e := pinBoth a u (show twin h b w x (phase h w z' i' (odds x i')) (phase h w v' j' (odds (x+1) j')) from ⟨_,_,_,_,s,d,by assumption,by assumption,c,k,rfl,rfl⟩)
  rcases le_total (odds x i') (odds (x+1) j') with m|m
  · exact oriented u r b0 (by omega) s d (q:=odds (x+1) j'-odds x i') (by omega)
      (by omega) (by omega) (by omega) (fun p => k (p.mp c))
  exact Or.symm (oriented u r (by omega) b0 d s (q:=odds x i'-odds (x+1) j') (by omega)
    (by omega) (by omega) (by omega) (fun p => k (p.mpr c)))

theorem size : ∃ C : ℕ, ∀ b w Q : ℕ, 7≤w → w≤b →
    (1+(w-5).sqrt)*(listAt b w Q).card ≤ C*(b+5-w+Q)*2^(b-1) := by
  obtain ⟨C,h⟩ := IslandPortRatioRate.total
  refine ⟨C,fun b w Q v u => ?_⟩
  have := h (w-5) (b+4-w) Q
  rwa [show b+4-w+(w-5)=b-1 by omega,show b+4-w+Q+1=b+5-w+Q by omega] at this
#print axioms size
#print axioms realPair
end
end IslandPortRatioTwin
