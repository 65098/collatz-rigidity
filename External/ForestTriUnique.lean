import StripTriGraph

namespace ForestTriUnique
open GuardDualTable StripTriGraph ForestBucketGrid Finset Classical
variable {n : ℕ} {S : Finset ℕ} {D : ℕ → Data n}

theorem row (a : 5000≤n) (g : Uniform S D) {i i' : ℕ} (u : i∈S) (v : i'∈S)
    {j r k j' r' k' : Fin (n+1)} (m : (D i).h r=(D i').h r')
    (c : code (D i) j r k=code (D i') j' r' k') : i=i' := by
  have b := g.1.1.1
  have e := middle a (b.1 i u) (b.1 i' v) m c
  by_contra ne
  exact (b.2.2 i u i' v ne r r').2.2 e.2

theorem edge (a : 5000≤n) (g : Uniform S D) {i i' : ℕ} (u : i∈S) (v : i'∈S)
    {j r k j' r' k' : Fin (n+1)} (h : (D i).h j=(D i').h j')
    (m : (D i).h r=(D i').h r') (l : (D i).h k=(D i').h k')
    (c : code (D i) j r k=code (D i') j' r' k') :
    ((D i).z j,(D i).v k)=((D i').z j',(D i').v k') := by
  obtain rfl := row a g u v m c
  have inj := (g.1.1.1.1 i u).1
  rw [inj h,inj l]

/-- Realization must use an index of this specific table. -/
def Inside (S : Finset ℕ) (D : ℕ → Data n) (h m l : ℕ) (c : Code) (e : ℕ × ℕ) :=
  ∃ i∈S, ∃ j r k, (D i).h j=h ∧ (D i).h r=m ∧ (D i).h k=l ∧
    code (D i) j r k=c ∧ ((D i).z j,(D i).v k)=e

theorem bound (a : 5000≤n) (g : Uniform S D) {h m l : ℕ} {c : Code}
    {E : Finset (ℕ × ℕ)} (p : ∀ e∈E, Inside S D h m l c e) : E.card≤1 := by
  apply card_le_one.mpr
  intro e u f v
  obtain ⟨i,s,j,r,k,x,y,z,t,rfl⟩ := p e u
  obtain ⟨i',s',j',r',k',x',y',z',t',rfl⟩ := p f v
  exact edge a g s s' (x.trans x'.symm) (y.trans y'.symm) (z.trans z'.symm) (t.trans t'.symm)

theorem localCount (a : 5000≤n) (g : Uniform S D) (h m l : ℕ) (c : Code) :
    ((graph n h m l c).filter (Inside S D h m l c)).card≤1 :=
  bound a g (fun _ v => (mem_filter.mp v).2)

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestTriUnique.row, #[`StripTriGraph.middle, `ForestBucketGrid.Uniform]),
      (`ForestTriUnique.edge, #[`ForestTriUnique.row]),
      (`ForestTriUnique.bound, #[`ForestTriUnique.edge, `Finset.card_le_one]),
      (`ForestTriUnique.localCount, #[`ForestTriUnique.bound, `StripTriGraph.graph])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end ForestTriUnique
