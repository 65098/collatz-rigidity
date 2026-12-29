-- Lean 4.30.0-rc2. Adaptive extension of IslandPortRatioOrdered.pack.
-- At turn i the rule sees the whole prefix of real fans, their choices and the current fan.
import StripPoolRates
namespace StripPoolOnline
open GuardDualTable GuardLinkFan ForestGateFamily Finset Classical GateTest Filter
open StripPoolFork StripPoolTrace StripPoolSample StripPoolCharge StripPoolChoice
open StripPoolPacking StripPoolAfter StripNearTest StripPoolPolicy IslandPortRatioOrdered
open IslandPortRatioPoolMatch IslandPortRatioPoolWord ForestPoolPairs
noncomputable section
variable {n : ℕ}
abbrev Rule (n : ℕ) := (i : ℕ) → (Fin i → Sample n) → Policy n
def allowed (r : Rule n) := ∀ i, i<count n → ∀ past, Can (r i past)
def Chose (r : Rule n) (f : ℕ → Sample n) (m : ℕ) :=
  ∀ i<m,Done (r i (fun k => f k.val)) (f i)
theorem chooseNow (h : Ready n) {pol : Policy n} (p : Can pol)
    (U : Finset ℕ) (u : U.card≤room n/2) :
    ∃ P : Sample n, Valid P ∧ Done pol P ∧ P.2.card≤num n+1 ∧ U⊆P.1.U := by
  obtain ⟨F,j,r,k,L,R,z,D,g⟩ := h.2 U
  let Q : FanData n := ⟨U,F,j,r,k,L,R,z,D⟩
  have b : Good Q := ⟨by change U.card≤room n;omega,g⟩
  obtain ⟨W,t,l,d⟩ := p Q b
  refine ⟨sample Q W,⟨b,?_⟩,⟨W,t,l,d,rfl⟩,?_,Subset.rfl⟩
  · intro e v
    obtain ⟨i,m,rfl⟩ := mem_image.mp v
    have s := peerReal b
    refine ⟨s.2.2,?_⟩
    rcases mem_insert.mp m with rfl|c
    · exact (g.2.2.2.2.2.2.1 _ s.2.2).2.1
    exact (mem_erase.mp (t c)).2
  apply card_image_le.trans
  apply (card_insert_le ..).trans
  exact Nat.add_le_add_right l.le _

theorem build (h : Ready n) {r : Rule n} (p : allowed r) {m : ℕ} (l : m≤count n) :
    ∃ f : ℕ → Sample n, Ordered m (fun _ => True) f ∧ Chose r f m ∧
      ∀ i<m,(lot (f i)).card≤(num n+1)*fee n := by
  have a := h.1
  have c := (Nat.mul_le_mul_right (factor n)
    (Nat.mul_le_mul_right ((num n+1)*fee n) l)).trans (StripPoolPolicy.prices a)
  induction m with
  | zero =>
    obtain ⟨P,_⟩ := chooseNow h (can a) ∅ (by simp)
    exact ⟨fun _ => P,by simp [Ordered],by simp [Chose],by simp⟩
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
        apply lift (StripPreSpan.size a (A.2 0).1).1 U b0 (inside a (prev i (by omega)).1 o) (inside a r0 r1)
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
#print axioms chooseNow
#print axioms build
end
end StripPoolOnline
