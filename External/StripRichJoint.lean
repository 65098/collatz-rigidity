-- Lean 4.30.0-rc2. Two arbitrary tables, two non-designated rows, arbitrary extra columns.
import StripRichRect
namespace StripRichJoint
open GuardLinkScale GuardDualTable GuardDualSlope ForestGateFamily ForestLateScale GuardLinkRect
open StripRichClosed StripFuzzyRows StripFuzzyExtra StripFuzzySpan Finset Classical
noncomputable section
variable {n : ℕ} {D E : ℕ → Data n} {S T : Finset ℕ} {i m : ℕ}
def mates (S : Finset ℕ) (D : ℕ → Data n) (i : ℕ) (r : Col n) (b : Bool) :=
  (near S D (mark (D i) r b)).erase i
theorem many (g : Closed S D) (u : i∈S) (r : Col n) (b : Bool) :
    mass n ≤ (mates S D i r b).card := by
  have h := g.1.2 i u r b
  have v : i∈near S D (mark (D i) r b) := mem_filter.mpr ⟨u,rfl⟩
  rw [mates,card_erase_of_mem v];omega
theorem locate {r : Col n} {b : Bool} {x} (w : x∈mates S D i r b) :
    x≠i ∧ x∈S ∧ out (D x) r b/reach n=out (D i) r b/reach n := by
  obtain ⟨ne,t⟩ := mem_erase.mp w
  obtain ⟨s,q⟩ := mem_filter.mp t
  exact ⟨ne,s,congrArg (fun a : Label n => a.2.2) q⟩
theorem around {x y : ℕ} (e : x/reach n=y/reach n) : Around x y (reach n) := by
  have p : 0<reach n := Nat.two_pow_pos _
  have := Nat.mod_add_div x (reach n)
  have := Nat.mod_add_div y (reach n)
  have := Nat.mod_lt x p
  have := Nat.mod_lt y p
  have t := congrArg (reach n * ·) e
  dsimp only at t
  unfold Around;omega

theorem pair (a : 2^128≤n) (g : Closed S D) (h : Closed T E) (u : i∈S) (v : m∈T)
    {r s : Col n} {b : Bool} (link : out (D i) r b=out (E m) s b)
    {x y} (p : x∈mates S D i r b) (q : y∈mates T E m s b)
    {j k : Col n} (d : Offset ⟨r,s,b⟩ j k 14 (D i) (E m)) :
    Protected n ((D x).z j) ((E y).v k) := by
  obtain ⟨_,l,t⟩ := locate p
  obtain ⟨_,o,w⟩ := locate q
  have near : Around (out (D x) r b) (out (E y) s b) (reach n) :=
    around (t.trans ((congrArg (· / reach n) link).trans w.symm))
  have f := g.1.1.1.1.1.1.1.1.1.1.1.1.1.2.1 i u x l
  have z := h.1.1.1.1.1.1.1.1.1.1.1.1.1.2.1 m v y o
  apply extra (A:=⟨r,s,b⟩) a g.1.1 l (data h.1.1 o) _ near
  change (D i).h r+(E m).h k+14≤(D i).h j+(E m).h s at d
  rwa [(f r).1,(f j).1,(z k).1,(z s).1] at d

theorem distinct (g : Closed S D) (i : ℕ) (r j : Col n) (b c : Bool) :
    Set.InjOn (fun x => out (D x) j c) (mates S D i r b) := by
  have inj := ForestCoreSync.matching g.1.1.1.1.1.1.1.1.1.1.1.1.1 j j
  intro x p y q e
  cases c
  · exact inj.1 (locate p).2.1 (locate q).2.1 e
  exact inj.2 (locate p).2.1 (locate q).2.1 e

theorem product (a : 2^128≤n) (g : Closed S D) (h : Closed T E) (u : i∈S) (v : m∈T)
    {r s : Col n} {b : Bool} (link : out (D i) r b=out (E m) s b)
    {j k : Col n} (d : Offset ⟨r,s,b⟩ j k 14 (D i) (E m)) :
    let L := (mates S D i r b).image fun x => (D x).z j
    let R := (mates T E m s b).image fun y => (E y).v k
    mass n≤L.card ∧ mass n≤R.card ∧
      (D i).z j∉L ∧ (E m).v k∉R ∧ ∀ z∈L,∀ t∈R, Protected n z t := by
  intro L R
  have f := (ForestCoreSync.matching g.1.1.1.1.1.1.1.1.1.1.1.1.1 j j).1
  have z := (ForestCoreSync.matching h.1.1.1.1.1.1.1.1.1.1.1.1.1 k k).2
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact (many g u r b).trans_eq (card_image_of_injOn (distinct g i r j b false)).symm
  · exact (many h v s b).trans_eq (card_image_of_injOn (distinct h m s k b true)).symm
  · intro l
    obtain ⟨x,p,e⟩ := mem_image.mp l
    exact (locate p).1 (f (locate p).2.1 u e)
  · intro l
    obtain ⟨x,p,e⟩ := mem_image.mp l
    exact (locate p).1 (z (locate p).2.1 v e)
  intro X t Y l
  obtain ⟨x,p,rfl⟩ := mem_image.mp t
  obtain ⟨y,q,rfl⟩ := mem_image.mp l
  exact pair a g h u v link p q d

#print axioms many
#print axioms pair
#print axioms distinct
#print axioms product
end
end StripRichJoint
