import LocalPhase
import StripLines

namespace LocalLine
open StripLines IslandLadderLog StripClock

private theorem first {h : ℕ} {p : ℕ × ℕ} {t : Tag} {a : ℝ} {u v : ℤ}
    (l : 2^128≤h) (e : StripTiles.Exact h (h/2) p.1 p.2 u v)
    (m : OnLine h (h/2) p t a) : t.1 = (u+span h).toNat := by
  obtain ⟨x,i,j,r,g,b,c,d,f,w,_⟩ := m
  have z := (StripTiles.half l e
    ⟨x,i,j,r,g,b,c,d,f,rfl,rfl⟩ rfl rfl).1
  omega

theorem select {h : ℕ} {R : Finset (ℕ × ℕ)} (l : 2^128≤h) (c : LocalPhase.Cluster h R) :
    ∃ B ⊆ R, Aligned h (h/2) B ∧ h < 2*(12*step h+5)*B.card := by
  classical
  obtain ⟨⟨m,u,v,w⟩,big,_⟩ := c
  have fit := (StripSpan.half l).1
  have labels (p : ℕ × ℕ) : ∃ t : Tag, p ∈ R →
      t ∈ palette h ∧ ∃ a, OnLine h (h/2) p t a := by
    by_cases j : p ∈ R
    · obtain ⟨t,b,g⟩ := tag (p:=p) fit (m.1 p j)
      exact ⟨t, fun _ => ⟨b,g⟩⟩
    exact ⟨(0,0,0),fun e => (j e).elim⟩
  choose t f using labels
  have bits (p) (j : p∈R) : (t p).2.1 < 2 ∧ (t p).2.2 < 12*step h+5 := by
    have i := (f p j).1
    simp only [palette,Finset.mem_product,Finset.mem_range] at i
    exact i.2
  let color (p : ℕ × ℕ) : Fin (2*(12*step h+5)) :=
    if j : p∈R then ⟨2*(t p).2.2+(t p).2.1,by have := bits p j; omega⟩
    else ⟨0,by omega⟩
  obtain ⟨B,s,k,b,e,r,g⟩ := MatchingClass.extract m
    (Finset.card_pos.mp (by omega)) color
  obtain ⟨mt,a,z⟩ := f e (s r)
  obtain ⟨lo,hi⟩ := (slope fit z z).2
  have line (p) (j : p∈B) : OnLine h (h/2) p (t e) a := by
    obtain ⟨d,y⟩ := (f p (s j)).2
    have eq : t p = t e := by
      refine Prod.ext ((first l (w p (s j)) y).trans (first l (w e (s r)) z).symm) ?_
      have o := congrArg Fin.val (g p j)
      simp only [color,dif_pos (s j),dif_pos (s r)] at o
      have := bits p (s j)
      have := bits e (s r)
      exact Prod.ext (by omega) (by omega)
    rw [eq] at y
    rwa [(slope fit z y).1]
  refine ⟨B,s,⟨k,?_,t e,mt,a,lo,hi,line⟩,big.trans_le b⟩
  intro p j q i d
  exact ordered (line p j) (line q i) (by linarith) d
    (fun eq => d.ne (congrArg Prod.fst (k.2.2 j i eq)))

open Lean in
run_cmd do
  for (n,deps) in #[
      (``first, #[`StripTiles.half]),
      (`LocalLine.select, #[`MatchingClass.extract, `StripLines.tag, `StripLines.slope,
        `StripLines.ordered, ``first])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end LocalLine
