import ForestPathHeight
import ForestPathCount

namespace ForestPathResult
open ForestGateFamily ForestOddTight Clock24 CrossScale Filter Finset GateTest ForestPathImage FloorVisits

def Budget (n : ℕ) :=
  let a := gate n
  ∃ d≤height n/50,0<d ∧ ∃ m,3^(m+1)<2^(d+1) ∧
    (residues d m).card≤(d-1).choose m ∧
    ∃ C:Finset ℕ,2^(a-89*height n/1000000)<C.card ∧
      C.card≤(residues d m).card*((2^(a-1)-1)/3^(m+1)+1) ∧
      ∀ b∈C,2^a<2*b ∧ b≤2^a ∧ b%3^(m+1)∈residues d m

theorem budget {n : ℕ} (h:2^128≤n) (g:ForestSlotResult.Family n) : Budget n := by
  obtain ⟨i,_,j,_,D,_,Q,u,_,p,k,S,L,C,s,B,t,T,U,m,_,M⟩ := g
  let r := height n/3
  let x := fun b => i+2^r*Q b
  let y := fun b => j+2^r*Q b
  have X (b) (I:b∈C) : Landing (2^gate n) (x b) b u := (L b (s I) i (by simp)).1
  have Y (b) (I:b∈C) : Landing (2^gate n) (y b) b u := (L b (s I) j (by simp)).1
  have pos : 0<gate n := by
    have := (scale h).1
    have e : 8≤IslandPortRatioFutureScale.E n := by unfold IslandPortRatioFutureScale.E;omega
    unfold gate IslandPortRatioRelayTop.top
    omega
  have H (b) (I:b∈C) : Landing (2^gate n) (run (x b) t) b (u-t) ∧
      odds (run (x b) t) (u-t)=m ∧ run (x b) t%3=2 := by
    refine ⟨⟨?_,(X b I).2.1,?_⟩,(M b I).2.2⟩
    · rw [←shifted,Nat.add_sub_of_le T.le,(X b I).1]
    · intro v V
      rw [←shifted]
      exact (X b I).2.2 _ (by omega)
  have P := Nat.sub_pos_of_lt T
  obtain ⟨w,W⟩ := card_pos.mp ((Nat.two_pow_pos _).trans B)
  have ne : x w≠y w := by
    intro eq
    have e := Nat.add_right_cancel (show i+2^r*Q w=j+2^r*Q w from eq)
    rw [e,Nat.dist_self] at D
    exact (Nat.two_pow_pos _).not_ge D
  exact ⟨u-t,by omega,P,m,ForestPathHeight.high (X w W) (Y w W) ne T
    (M w W).1 (M w W).2.1 (M w W).2.2.1,ForestPathCount.count P,C,B,
    cap pos P (fun b => run (x b) t) H,fun b I => hit P (H b I).1 (H b I).2.1 (H b I).2.2⟩

theorem forced (bad : ∃ x,0<x ∧ ¬Converges x) :
    ∃ᶠ n in atTop,2^128≤n ∧ Budget n :=
  (ForestSlotResult.forced bad).mono fun _ h => ⟨h.1,budget h.1 h.2⟩
open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestPathResult.budget, #[`ForestPathHeight.high,`ForestPathCount.count,`ForestPathImage.cap,`ForestPathImage.hit]),
      (`ForestPathResult.forced, #[`ForestSlotResult.forced,`ForestPathResult.budget])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestPathResult
