import GuardLinkDelta
import IslandPortRatioWords

namespace ForestFanDecode
open GuardDualTable GuardLinkFan GuardLinkSuffix IslandPortRatioFour IslandPortRatioWords
open GuardLinkRect StripTriGraph StripTriStamp Finset

theorem decode {n : ℕ} {F : Data n} {j r k : Fin (n+1)} {L R : Finset ℕ}
    {z v w : ℕ} {P Q : Port n} {x y u : ℕ}
    (a : 5000≤n) (l : F.h k<F.h r) (b : F.h r<F.h j)
    (g : Chosen F j r k L R z v P) (h : Chosen F j r k L R z w Q)
    (t : x∈P.S) (s : y∈Q.S) (e : mid P x=mid Q y) (c : u≤cut n)
    (d : word (P.D x) P.a u=word (Q.D y) Q.a u)
    (f : side (P.D x) P.a P.c=side (Q.D y) Q.a Q.c) : low P x=low Q y := by
  obtain ⟨A,C,B,G,H⟩ := labels g t
  obtain ⟨A',C',B',G',H'⟩ := labels h s
  have J := g.1.1.1.1
  have K := h.1.1.1.1
  have p := (J.1.1.1.1.2.1 P.i g.2.1 x t P.a).1.symm.trans g.2.2.1.2.1
  have q := (K.1.1.1.1.2.1 Q.i h.2.1 y s Q.a).1.symm.trans h.2.2.1.2.1
  have U := (J.2.2.1 P.i g.2.1 x t P.a).symm.trans
    (congrArg (fun a : Code => a.1.1) g.2.2.1.2.2.2.2.1)
  have V := (K.2.2.1 Q.i h.2.1 y s Q.a).symm.trans
    (congrArg (fun a : Code => a.1.1) h.2.2.1.2.2.2.2.1)
  have M := (GuardLinkPivot.recoverEq a A A' (B.trans B'.symm) (H.trans H'.symm)).mp (.inl e)
  have eq : code (Q.D y) Q.a Q.b Q.c = code (P.D x) P.a P.b P.c :=
    Prod.ext (Prod.ext (V.trans U.symm) (Prod.ext (H'.trans H.symm) (G'.trans G.symm))) M.symm
  let left : Finset ℕ := {(P.D x).z P.a,(Q.D y).z Q.a}
  let right : Finset ℕ := {low P x, low Q y}
  have dx : Witness (P.D x) P.a P.b P.c left right (P.D x) P.a P.b P.c :=
    ⟨A,rfl,rfl,rfl,rfl,by simp [left],by simp [right,low]⟩
  have dy : Witness (P.D x) P.a P.b P.c left right (Q.D y) Q.a Q.b Q.c :=
    ⟨A',q.trans p.symm,B'.trans B.symm,C'.trans C.symm,eq,by simp [left],by simp [right,low]⟩
  exact IslandPortRatioWords.decode a (by rw [C,p];exact l.trans b) dx dy
    (congrArg Prod.fst (propagate a b g h t s e)) c d f

open Lean in
run_cmd do
  let n := `ForestFanDecode.decode
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in #[`GuardLinkFan.propagate, `GuardLinkSuffix.labels, `GuardLinkPivot.recoverEq,
      `IslandPortRatioWords.decode] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"

end ForestFanDecode
