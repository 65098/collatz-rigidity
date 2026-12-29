-- Adapted from IslandPortRatioRelayOrder and IslandPortRatioRelayNested for a compressed subset.
-- Lean 4.30.0-rc2. Greedy packing shared across all gates.
import ForestGateSpread
import ForestGatePrice
namespace ForestGateOrder
open ForestGateFamily Finset Classical FloorVisits StripPreSpan StripNearTest CrossScale Clock24
open IslandPortRatioRelayChain IslandPortRatioDirectPack IslandPortRatioRelayDrop
open IslandPortRatioGroupPrice IslandPortRatioRelayDensity IslandPortRatioRelayTop
open IslandPortRatioRelayMask GuardDualTable GuardLinkFlowReal IslandPortRatioRelayAvoid
noncomputable section
variable {n b z : ℕ} {D : ℕ → Data n} {V : Finset ℕ}
open IslandPortRatioRelayRead
open IslandPortRatioRelayMatch IslandPortRatioGroupJoint IslandPortRatioGroupLayer
open IslandPortRatioFutureCode IslandPortRatioGroupCount Filter GateTest
variable {F : ℕ → Key n}

open IslandPortRatioRelayResult
def count (n b : ℕ) := 2^b / ForestGateSpread.cost n / ((n+1)*2)
local notation "amt" => ForestGateOrder.count
local notation "hi" => IslandPortRatioRelayTop.top
def AtGate (n b i : ℕ) := 5*stop n≤b ∧ b≤hi n ∧ i<amt n b
def Sep (b : ℕ) (P Q : Data n) :=
  ∀ j c j' c', mark b P j c≠mark b Q j' c'
theorem extend (s : ForestGateSpread.Spread D V) (m : ℕ) :
    ∃ f : ℕ → ℕ,∀ i<m,(∃ b,AtGate n b i) →
      f i∈V ∧ ∃ b,AtGate n b i ∧ (∀ d,AtGate n d i → b≤d) ∧
        ∀ k < i,Sep b (D (f k)) (D (f i)) := by
  induction m with
  | zero => exact ⟨id,by simp⟩
  | succ m ih =>
    obtain ⟨f,H⟩ := ih
    by_cases e : ∃ b,AtGate n b m
    · let b := Nat.find e
      obtain ⟨g,l,q⟩ := Nat.find_spec e
      have p : stop n≤b := by unfold b;omega
      have pick (U : Finset ℕ) (u : U.card≤2^b/ForestGateSpread.cost n) :
          ∃ i,i∈V ∧ (marks b (D i)).card≤(n+1)*2 ∧ ∀ y∈U,∀ z∈marks b (D i), y≠z := by
        by_cases h : ∀ i∈V,∃ j c,mark b (D i) j c∈U
        · choose! j c H using h
          have v := (s (fun i => out (D i) (j i) (c i)) (fun i _ => ⟨_,_,rfl⟩)).2 b p l
          refine False.elim (v.not_ge ((Nat.mul_le_mul_right _ ((card_le_card ?_).trans u)).trans ?_))
          · intro x X; obtain ⟨i,I,rfl⟩ := mem_image.mp X;exact H i I
          rw [mul_comm];exact Nat.mul_div_le ..
        push Not at h
        obtain ⟨i,I,e⟩ := h
        refine ⟨i,I,card_image_le.trans (by simp),?_⟩
        intro y Y z Z eq
        obtain ⟨⟨j,c⟩,_,rfl⟩ := mem_image.mp Z
        exact e j c (eq ▸ Y)
      let U := (range m).biUnion fun k => marks b (D (f k))
      have u : U.card≤2^b/ForestGateSpread.cost n := by
        apply card_biUnion_le.trans
        apply (sum_le_card_nsmul _ _ ((n+1)*2) (fun i _ => card_image_le.trans (by simp))).trans
        rw [smul_eq_mul,card_range]
        exact (Nat.mul_le_mul_right _ q.le).trans (by unfold ForestGateOrder.count;rw [mul_comm];exact Nat.mul_div_le ..)
      obtain ⟨x,X,_,A⟩ := pick U u
      refine ⟨fun i => if i=m then x else f i,?_⟩
      intro i I E
      by_cases v : i=m
      · subst i
        simp only
        refine ⟨X,b,Nat.find_spec e,fun d h => Nat.find_min' e h,?_⟩
        intro k K j c j' c'
        rw [if_neg K.ne]
        exact A _ (mem_biUnion.mpr ⟨k,mem_range.mpr K,mem_image.mpr ⟨(j,c),mem_univ _,rfl⟩⟩)
          _ (mem_image.mpr ⟨(j',c'),mem_univ _,rfl⟩)
      obtain ⟨t,d,u',w,y⟩ := H i (by omega) E
      simp only [if_neg v]
      refine ⟨t,d,u',w,?_⟩
      intro k K;rw [if_neg (by omega : k≠m)];exact y k K
    refine ⟨f,?_⟩
    intro i I E
    have ne : i≠m := fun h => e (h ▸ E)
    exact H i (by omega) E

def Nested (D : ℕ → Data n) (V : Finset ℕ) (F : ℕ → Key n) :=
  ∃ f : ℕ → ℕ,∀ b,5*stop n≤b → b≤IslandPortRatioRelayTop.top n →
  (∀ i<ForestGateOrder.count n b,f i∈V) ∧ ∀ i<ForestGateOrder.count n b,∀ k<ForestGateOrder.count n b,i≠k →
    F (f i)≠F (f k) ∧
    ∀ x∈V,F x=F (f i) → ∀ y∈V,F y=F (f k) → ∀ j c j' c',
      mark b (D x) j c≠mark b (D y) j' c' ∧
      ∀ t≤deadline n b,∀ v≤deadline n b,run (out (D x) j c) t≠run (out (D y) j' c') v
theorem nested (a : 2^128≤n) (o : Pool D) (r : ∀ i<sizeN n,Stable (D i))
    (s : V⊆range (sizeN n)) (h : ForestGateSpread.Spread D V) (g : TogetherAt D V F) : Nested D V F := by
  obtain ⟨f,E⟩ := extend h
    (ForestGateOrder.count n (IslandPortRatioRelayTop.top n))
  refine ⟨f,?_⟩
  intro b p l
  have v := Nat.div_le_div_right (c:=(n+1)*2)
    (Nat.div_le_div_right (c:=ForestGateSpread.cost n) (Nat.pow_le_pow_right (by decide : 0<2) l))
  have J i (I : i<ForestGateOrder.count n b) :=
    E i (I.trans_le v) ⟨b,p,l,I⟩
  have H i I := (J i I).1
  have link x (X : x∈V) d (w : 5*stop n≤d) (u : d≤b) j c :
      IslandPortRatioRelayRead.read d (mark b (D x) j c)=mark d (D x) j c := by
    have I := mem_range.mp (s X)
    have sh : GuardDualSlope.out (D x) j c∈shell n := StripPoolFour.inside a (o.1 x I).1 j c
    obtain ⟨m,_,_,L,_⟩ := follow a (r x I j c).1 sh (r x I j c).2 l (by omega)
    obtain ⟨t,_,_,T,_⟩ := follow a (r x I j c).1 sh (r x I j c).2 (u.trans l) (by omega)
    have mt : m≤t := le_of_not_gt fun e => (L.2.2 _ e).not_ge
      ((le_trans (le_of_eq T.1) T.2.1).trans (Nat.pow_le_pow_right (by decide) u))
    have y := IslandPortRatioRelayMatch.suffix T mt
    rw [L.1] at y;exact y
  have R0 i (I : i<ForestGateOrder.count n b) k (K : k<ForestGateOrder.count n b)
      (ne : i<k) : Sep b (D (f i)) (D (f k)) := by
    obtain ⟨d,u,w,y⟩ := (J k K).2
    have z := w b ⟨p,l,K⟩
    intro j c j' c' e
    apply y i ne j c j' c'
    rw [←link _ (H i I) _ u.1 z,←link _ (H k K) _ u.1 z,e]
  have R i (I : i<ForestGateOrder.count n b) k (K : k<ForestGateOrder.count n b) (ne : i≠k) : Sep b (D (f i)) (D (f k)) := by
    rcases ne.lt_or_gt with e|e
    · exact R0 i I k K e
    exact fun j c j' c' => (R0 k K i I e j' c' j c).symm
  have eq x (X : x∈V) y (Y : y∈V) (e : F x=F y) j c :
      mark b (D x) j c=mark b (D y) j c := by
    unfold mark endB;rw [(g x X y Y e j c _ le_rfl).1]
  have track x (X : x∈V) j c t (T : t≤deadline n b) :
      IslandPortRatioRelayRead.read b (run (out (D x) j c) t)=mark b (D x) j c := by
    have I := mem_range.mp (s X)
    have u : out (D x) j c∈shell n := StripPoolFour.inside a (o.1 x I).1 j c
    obtain ⟨m,M,_,L,_⟩ := follow a (r x I j c).1 u (r x I j c).2 l (by omega)
    have e := IslandPortRatioRelaySpeed.speed u (r x I j c).2 p
      (by unfold IslandPortRatioRelayTop.top at l;omega : b≤height n) (t:=m) (le_trans (le_of_eq L.1) L.2.1)
    exact IslandPortRatioRelayMatch.suffix L (by unfold deadline at T;omega)
  refine ⟨H,?_⟩
  intro i I k K ne
  refine ⟨fun e => R i I k K ne 0 false 0 false (eq _ (H i I) _ (H k K) e 0 false),?_⟩
  intro x X A y Y B j c j' c'
  have z : mark b (D x) j c≠mark b (D y) j' c' := by
    rw [eq _ X _ (H i I) A,eq _ Y _ (H k K) B]
    exact R i I k K ne _ _ _ _
  refine ⟨z,?_⟩
  intro t T v W e
  apply z
  rw [←track x X j c t T,←track y Y j' c' v W,e]

theorem lower {n b : ℕ} (a : 2^128≤n) (l : height n/1000≤b) :
    2^(b-height n/100000) ≤ ForestGateOrder.count n b := by
  have p := ForestGatePrice.price a l
  have k : 0<Fintype.card (ForestReversePrice.Key n) := Fintype.card_pos
  rw [mul_comm] at p
  have q := (Nat.le_div_iff_mul_le k).mpr p.le
  unfold IslandPortRatioRelayMatch.many at q
  unfold ForestGateOrder.count ForestGateSpread.cost
  rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul] at q
  rw [Nat.div_div_eq_div_mul,mul_right_comm,mul_assoc (loss n)]
  exact q
end

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestGateOrder.extend, #[`Finset.card_biUnion_le,`Nat.mul_div_le]),
      (`ForestGateOrder.nested, #[`ForestGateOrder.extend,`IslandPortRatioRelayRead.follow,
        `IslandPortRatioRelayMatch.suffix,`IslandPortRatioRelaySpeed.speed]),
      (`ForestGateOrder.lower, #[`ForestGatePrice.price,`Nat.div_div_eq_div_mul])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end ForestGateOrder
