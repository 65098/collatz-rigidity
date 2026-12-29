-- Adapted from ForestOrbitPack.pack to the actual first return. Lean 4.30.0-rc2.
import GuardLinkOrbitReturn
namespace GuardLinkOrbitRange
open GuardLinkOrbitReturn StripPoolCharge
open GuardDualFuture ForestGateFamily GuardDualTable StripPoolAfter StripPoolClock
open StripNearTest StripPoolPhase StripPoolShield FloorVisits CrossScale Clock24 Finset Classical
open ForestOrbitBins
noncomputable section

theorem pack {n b : ℕ} (W : Finset ℕ) (z : ℕ → ℕ)
    (s : ∀ i∈W,z i∈shell n)
    (g : ∀ i∈W,∀ j∈W,i≠j → Shield n (z i) (z j))
    (d : b≤depth n) (a : 2^128≤n) (r : b<first n) :
    W.card*(b+1)≤GuardLinkTopWindow.K n := by
  let S := W ×ˢ range (b+1)
  let B := 3^b*2^height n
  have h : 0<B := by unfold B; positivity
  let X := fun i : ℕ × ℕ => 3^i.2*z i.1
  have good (i) (I : i∈S) : i.1∈W ∧ i.2≤b := by
    simpa [S] using I
  have pos (i) (I : i∈S) : 0<z i.1 :=
    lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp (s _ (good i I).1)).1
  have norm (i) (I : i∈S) : ∃ l : ℕ,B≤2^l*X i ∧ 2^l*X i<2*B := by
    have := pos i I
    apply normalize B _ (by unfold X; positivity)
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (good i I).2)
      (mem_Ioc.mp (s _ (good i I).1)).2
  choose! l box using norm
  let F := fun i => 2^l i*X i
  have eq (i) (I : i∈S) (j) (J : j∈S)
      (c : Close (GuardLinkTopWindow.K n) (F i) (F j)) : i=j := by
    obtain ⟨u,v⟩ := good i I
    obtain ⟨w,y⟩ := good j J
    have L (k) (K : k∈W) : Landing (2^height n) (z k) (z k) 0 :=
      ⟨rfl,(mem_Ioc.mp (s _ K)).2,fun _ a => by omega⟩
    unfold F X at c
    by_cases e : i.1=j.1
    · rw [←e] at c
      exact Prod.ext e (GuardLinkOrbitReturn.self a (pos i I)
        (v.trans_lt r) (y.trans_lt r) c)
    rw [mul_left_comm,mul_left_comm (2^l j)] at c
    exact False.elim ((g _ u _ w e).2 _ _ _ _ (L _ u) (L _ w)
      (Nat.zero_le _) (Nat.zero_le _) _ (v.trans d) _ (y.trans d) _ _ c)
  have inj : Set.InjOn F S := by
    intro i I j J e
    apply eq i I j J
    rw [e]
    constructor <;> exact Nat.mul_le_mul_right _ (Nat.le_succ _)
  have t := bins n B h (S.image F) (by
    intro x X0
    obtain ⟨i,I,rfl⟩ := mem_image.mp X0
    exact box i I) (by
      intro x X0 y Y ne c
      obtain ⟨i,I,rfl⟩ := mem_image.mp X0
      obtain ⟨j,J,rfl⟩ := mem_image.mp Y
      exact ne (congrArg F (eq i I j J c)))
  rw [card_image_of_injOn inj] at t
  simpa [S] using t

def length (n : ℕ) := min (depth n+1) (first n)
theorem deep {n : ℕ} (a : 2^128≤n) : 627*height n/1000<depth n := by
  have H := (StripPoolRates.room a).1
  have L : 2^20*(speed n-20+1)≤2^speed n := by
    have r := Nat.lt_two_pow_self (n:=speed n-20)
    exact (Nat.mul_le_mul_left _ r).trans (by rw [←pow_add,Nat.add_sub_of_le (by unfold speed;omega : 20≤speed n)])
  unfold depth horizon
  unfold speed at L ⊢
  omega
theorem size {n : ℕ} (a : 2^128≤n) : 627*height n/1000<length n := by
  have d := deep a
  unfold length GuardLinkOrbitReturn.first
  split
  · rename_i h
    have := (lower a (Nat.find_spec h)).2
    omega
  omega

open StripPoolShieldJoint ForestPoolPairs ForestHiddenPrefix StripPoolSample StripPoolBlind
open GuardDualSlope IslandPortRatioPoolWord IslandPortRatioFineJoint
theorem words {n : ℕ} {f : ℕ → Sample n} {E W : Finset ℕ} {r : ℕ → ℕ → ℕ}
    (a : 2^128≤n) (p : ∀ i∈E,real (F f i)) (ne : E.Nonempty)
    (c : Protected f E W 0) (g : ∀ x∈W,RowsAt f x E (r x)) :
    W.card*length n≤GuardLinkTopWindow.K n := by
  obtain ⟨m,M⟩ := ne
  let z := fun x => out (atRow (F f m) (r x m)) 0 false
  have d := size a
  have H : length n=length n-1+1 := by omega
  rw [H]
  apply pack W z _ _ (by unfold length;omega) a (by unfold length at *;omega)
  · intro x X
    exact StripPoolFour.inside a (IslandPortRatioPoolWord.info (p m M) ((g x X).1 m M).1 0).1 0 false
  intro x X y Y h
  have u := (g x X).1 m M
  have v := (g y Y).1 m M
  exact (c x X y Y h m M m M _ u.1 _ v.1 u.2.1 v.2.1 0 false).1 0 false
#print axioms words
#print axioms size
end
end GuardLinkOrbitRange
