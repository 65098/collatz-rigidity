-- Lean 4.30.0-rc2. Only the time positions of the last q odd inputs are needed.
import GuardLinkContrast
namespace GuardLinkFinalOdds
open GuardDualTable GuardLinkFan GuardLinkSuffix GuardLinkRestart GuardLinkTwinKeys
open GuardLinkCollapse GuardLinkCohort GuardLinkContrast GuardLinkLoss
open IslandRestart CrossScale Clock24 OddCharge Finset Classical
noncomputable section
def last (x : ℕ) : ℕ → ℕ → List ℕ
  | 0,_ => []
  | _+1,0 => []
  | t+1,q+1 => if run x t%2=0 then last x t (q+1) else t::last x t q
def evalTimes : List ℕ → ℕ
  | [] => 0
  | t::s => 3*evalTimes s+2^t
theorem code (x t q : ℕ) : loss x t ≡ evalTimes (last x t q) [MOD 3^q] := by
  induction t generalizing q with
  | zero => simp [loss,top,OddCharge.base,odds,run,last,evalTimes,Nat.ModEq]
  | succ t ih =>
    cases q with
    | zero => simp [Nat.ModEq,Nat.mod_one]
    | succ q =>
      rw [exactLoss,last]
      split
      · exact ih _
      rw [evalTimes,pow_succ']
      exact ((ih q).mul_left' 3).add (show 2^t ≡ 2^t [MOD 3*3^q] from rfl)
variable {n : ℕ} {F : Data n} {j r k : Fin (n+1)} {L R : Finset ℕ} {z : ℕ}
variable {D : ℕ → Port n} {i : ℕ → ℕ} {V : Finset ℕ}
theorem unique (a : 2^128≤n) (l : F.h k<F.h r) (d : Ok F)
    (h : ∀ v∈V, Chosen F j r k L R z v (D v))
    {y} (s : ∀ v∈V, i v∈(D v).S ∧ low (D v) (i v)=y)
    {c} (b : c≤1) (sy : Sync (depth n (F.h k)) c D i V) :
    let q := prec n (F.h r) (F.h k)
    ∃ t≤cap n, ∃ u≤cap n,
      (∀ v∈V, First (depth n (F.h k)) (src (D v)+c) t ∧
        First (depth n (F.h k)) (raw (D v) (i v)+c) u) ∧
      Set.InjOn (fun v => last (src (D v)+c) t q) V ∧
      (V.image fun v => evalTimes (last (raw (D v) (i v)+c) u q)%3^q).card≤1 := by
  intro q
  obtain ⟨t,T,u,U,p,g⟩ := contrast a l d h s b sy
  have e := enough (by omega) (d.2 k).1 (d.2 r).1
  obtain ⟨I,M⟩ := g q e.2 e.1
  refine ⟨t,T,u,U,p,?_,?_⟩
  · intro v m w o f
    apply I m o
    change last (src (D v)+c) t q=last (src (D w)+c) t q at f
    have z0 := code (src (D v)+c) t q
    rw [f] at z0
    exact z0.trans (code _ _ _).symm
  have E : (fun v => evalTimes (last (raw (D v) (i v)+c) u q)%3^q) =
      (fun v => loss (raw (D v) (i v)+c) u%3^q) := funext fun _ => (code _ _ _).symm
  rw [E]
  exact M
#print axioms unique
end
end GuardLinkFinalOdds
