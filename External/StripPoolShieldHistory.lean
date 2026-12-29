-- Lean 4.30.0-rc2. Retain the full content of the external lists in StripPoolOnline.build.
import StripPoolShield
namespace StripPoolShieldHistory
open StripPoolOnline StripPoolShield StripPoolBlind StripPoolFrequent
open GuardDualTable GuardLinkFan ForestGateFamily Finset Classical GateTest Filter
open StripPoolFork StripPoolTrace StripPoolSample StripPoolCharge StripPoolChoice
open StripPoolPacking StripPoolAfter StripNearTest StripPoolPolicy IslandPortRatioOrdered
open IslandPortRatioPoolMatch IslandPortRatioPoolWord ForestPoolPairs
noncomputable section
variable {n : ℕ}

def History (m : ℕ) (f : ℕ → Sample n) :=
  (∀ i<m, Valid (f i) ∧ True) ∧
  ∀ j<m,∀ i<j,∀ y∈lot (f i),∀ z∈Universe (f j).1,Shield n y z

theorem base {m : ℕ} {f : ℕ → Sample n} (o : History m f) :
    Ordered m (fun _ => True) f :=
  ⟨o.1,fun j J i I y Y z Z => (o.2 j J i I y Y z Z).1⟩

theorem build (h : Ready n) {r : Rule n} (p : allowed r) {m : ℕ} (l : m≤count n) :
    ∃ f : ℕ → Sample n, History m f ∧ Chose r f m ∧
      ∀ i<m,(lot (f i)).card≤(num n+1)*fee n := by
  have a := h.1
  have c := (Nat.mul_le_mul_right (factor n)
    (Nat.mul_le_mul_right ((num n+1)*fee n) l)).trans (StripPoolPolicy.prices a)
  induction m with
  | zero =>
    obtain ⟨P,_⟩ := chooseNow h (can a) ∅ (by simp)
    exact ⟨fun _ => P,by simp [History],by simp [Chose],by simp⟩
  | succ m ih =>
    have t := (Nat.mul_le_mul_right (factor n)
      (Nat.mul_le_mul_right ((num n+1)*fee n) (Nat.le_succ m))).trans c
    obtain ⟨f,⟨prev,d⟩,old,s⟩ := ih ((Nat.le_succ m).trans l) t
    let U := (range m).biUnion fun i => lot (f i)
    have k : U.card≤m*((num n+1)*fee n) := by
      apply card_biUnion_le.trans
      apply (sum_le_card_nsmul _ _ _ (fun i t => s i (mem_range.mp t))).trans
      rw [smul_eq_mul,card_range]
    obtain ⟨P,v,g,l0,t0⟩ := chooseNow h (p m l (fun i => f i.val)) (extra n U)
      ((StripPoolAfter.size n U).trans ((Nat.mul_le_mul_right _ k).trans t))
    let f' := fun i => if i=m then P else f i
    have eq (i) (b : i≤m) : (fun j : Fin i => f' j.val)=(fun j : Fin i => f j.val) := by
      funext j
      exact if_neg (by have := j.isLt;omega)
    refine ⟨f',⟨?_,?_⟩,?_,?_⟩
    · intro i e
      unfold f';split
      · exact ⟨v,trivial⟩
      exact prev i (by omega)
    · intro j e i u
      unfold f'
      rw [if_neg (show i≠m by omega)]
      split
      · intro y o z h
        have b0 : y∈U := mem_biUnion.mpr ⟨i,mem_range.mpr (by omega),o⟩
        obtain ⟨w,w0,h0⟩ := mem_biUnion.mp h
        obtain ⟨x,x0,h1⟩ := mem_biUnion.mp h0
        have r0 : Valid (P.1,{(w,x)}) := by
          refine ⟨v.1,?_⟩
          intro e f0
          rw [mem_singleton.mp f0];exact ⟨w0,x0⟩
        have r1 : z∈lot (P.1,{(w,x)}) := mem_biUnion.mpr ⟨(w,x),mem_singleton_self _,h1⟩
        obtain ⟨A,B⟩ := facts r0 (mem_singleton_self _)
        apply StripPoolShield.lift a (U:=U) b0 (inside a (prev i (by omega)).1 o) (inside a r0 r1)
        intro y0 d0 s0
        exact (StripPoolTrace.far a A B v.1.1 (t0 d0) s0 h1).2
      exact d j (by omega) i u
    · intro i e
      rw [eq i (by omega)]
      rcases (Nat.le_of_lt_succ e).eq_or_lt with rfl|u
      · simpa [f'] using g
      simpa only [f',if_neg u.ne] using old i u
    intro i e
    unfold f';split
    · exact StripPoolSample.size l0
    exact s i (by omega)

#print axioms build
end
end StripPoolShieldHistory
