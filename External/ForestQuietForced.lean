import ForestQuietLarge
import ForestQuietBudget
import StripPoolRank
namespace ForestQuietForced
open ForestGateFamily ForestPoolPairs ForestHiddenPrefix StripPoolSample StripPoolBlind
open ForestJointSafe IslandPortRatioPalette IslandPortRatioRelay StripNearTest StripPoolAfter
open GuardDualSlope IslandPortRatioPoolWord Finset Classical GuardLinkJumpExtreme
open StripPoolPolicy IslandPortRatioFineJoint IslandPortRatioFinePack StripPoolOnline
open Filter GateTest
noncomputable section

theorem forced (bad : ∃ x,0<x ∧ ¬Converges x) :
    ∃ᶠ n in atTop, ∃ (f : ℕ → Sample n) (E : Finset ℕ), E.card=4 ∧
      (∀ i∈E,real (F f i)) ∧ (∀ i∈E,∀ j∈E,key (F f i)=key (F f j)) ∧
      ∀ Z : Finset ℕ,Z.card≤2^budget n 3 →
      ∃ (W : Finset ℕ) (r : ℕ → ℕ → ℕ) (C : Finset (Col n)),
        Joint f E Z W (height n/20000) ∧ Complex f E W 0 ∧
        (∀ x∈W, RowsAt f x E (r x)) ∧ n/2^100<C.card ∧
        ∃ i∈E,∃ j∈E,i≠j ∧ ∃ A⊆W,∃ B⊆W,Disjoint A B ∧
          2^(86*height n/100)≤A.card ∧ 2^(86*height n/100)≤B.card ∧
          ∀ x∈A,∀ y∈B,∀ l∈C,∀ b,¬jumps f r x y i j l b := by
  apply (IslandPortRatioFineResult.forced bad).mono
  rintro n ⟨a,h⟩
  obtain ⟨f,V,o,_,s,_,k,i,_,g⟩ := h _ (StripPoolRank.legal a)
  obtain ⟨E,e,c,m,_,_,_,u⟩ := g 3 (by decide)
  have p : ∀ i∈E,real (F f i) := fun i v => peerReal (o.1 i (mem_range.mp (s (e v)))).1.1
  have q := fun i v j t => k i (e v) j (e t)
  refine ⟨f,E,c,p,q,?_⟩
  intro Z z
  obtain ⟨_,_,_,_,U⟩ := u Z z
  obtain ⟨L,H,K⟩ := ForestQuietBudget.budget a
  obtain ⟨W,_,w,J,D⟩ := U 0 _ (87*height n/100) (Nat.zero_le _) L (by rw [c];exact H)
  obtain ⟨r,G,C,b,F⟩ := ForestQuietLarge.large a le_rfl ⟨i,m⟩ p q J
  refine ⟨W,r,C,J,D,fun x t => (G x t).1,b,?_⟩
  let v : Fin 4 ↪ ℕ := E.orderEmbOfFin c |>.toEmbedding
  have hv : ∀ i,v i∈E := fun i => E.orderEmbOfFin_mem c i
  let M := 2^(86*height n/100+8*(n+1))
  have mp : 0<M := Nat.two_pow_pos _
  have big : M*2<W.card := (show M*2≤2^(87*height n/100) by
    unfold M;rw [←pow_succ];exact Nat.pow_le_pow_right (by decide) K).trans_lt w
  obtain ⟨X,x,rX⟩ := le_card_iff_exists_subset_card.mp (show M≤W.card by omega)
  have y : M≤(W \ X).card := by rw [card_sdiff_of_subset x];omega
  obtain ⟨j,l,ne,A,t,B,rB,hA,hB,Z0⟩ := F v hv X x _ sdiff_subset
    (card_pos.mp (mp.trans_eq rX.symm)) (card_pos.mp (mp.trans_le y))
  have lb (T : Finset ℕ) (u : M≤2^(8*(n+1))*T.card) : 2^(86*height n/100)≤T.card := by
    unfold M at u
    rw [pow_add,mul_comm] at u
    exact Nat.le_of_mul_le_mul_left u (Nat.two_pow_pos _)
  exact ⟨v j,hv j,v l,hv l,ne,A,t.trans x,B,rB.trans sdiff_subset,
    disjoint_left.mpr (fun _ a b => (mem_sdiff.mp (rB b)).2 (t a)),
    lb A (rX.symm.le.trans hA),lb B (y.trans hB),Z0⟩
end
open Lean in
run_cmd do
  let n := `ForestQuietForced.forced
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in #[`IslandPortRatioFineResult.forced, `StripPoolRank.legal, `StripPoolPolicy.peerReal,
      `ForestQuietBudget.budget, `ForestQuietLarge.large, `Finset.le_card_iff_exists_subset_card] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"
end ForestQuietForced
