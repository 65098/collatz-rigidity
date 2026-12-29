import FluxSites
namespace FluxHeight
open Finset Classical NearLanding NearSites LandingFlux FluxTrim FluxClock FluxPeak FluxSites
open CrossScale Clock24 GateTest PooledSource PortResidualBand HeightGain
noncomputable section
variable {n k H b D C x z : ℕ}

theorem originEq (e : ¬Converges x) :
    x ∈ origin n H ↔ x ∈ origin n 0 := by
  have a (J : ℕ) : ¬Safe J (run x (100*n)) := by
    rintro ⟨t,r,_⟩
    exact e ((WordCover.reach x (100*n)).mpr ⟨t,r⟩)
  simp only [origin,mem_filter,atLayer,a]

theorem siteEq (e : ¬Converges z) : z ∈ sites n H k b ↔ z ∈ sites n 0 k b := by
  constructor <;> intro a <;> obtain ⟨Z,x,X,t,T,L⟩ := mem_filter.mp a
  · have u : ¬Converges x := fun v => e (L.1 ▸ (WordCover.reach x t).mp v)
    exact mem_filter.mpr ⟨Z,x,(originEq u).mp X,t,T,L⟩
  have u : ¬Converges x := fun v => e (L.1 ▸ (WordCover.reach x t).mp v)
  exact mem_filter.mpr ⟨Z,x,(originEq u).mpr X,t,T,L⟩

theorem rowEq (e : ¬Converges z) (j s : ℕ) :
    row n k H b j s z = row n k 0 b j s z := by
  ext x
  have u (t) (E : FloorVisits.Landing (2^b) x z t) :
      ¬Converges x ∧ ¬Converges (2^(100*j)*x) := by
    have f : ¬Converges x := fun v => e (E.1 ▸ (WordCover.reach x t).mp v)
    exact ⟨f,fun v => f (by simpa only [(SyracuseLift.zeros (100*j) x).1] using
      (WordCover.reach _ (100*j)).mp v)⟩
  constructor <;> intro a <;> obtain ⟨X,v,y,r,t,T,A,h⟩ := mem_filter.mp a
  · exact mem_filter.mpr ⟨(originEq (u t A).1).mp X,v,(originEq (u t A).2).mp y,r,t,T,A,h⟩
  exact mem_filter.mpr ⟨(originEq (u t A).1).mpr X,v,(originEq (u t A).2).mpr y,r,t,T,A,h⟩

theorem stable (e : ¬Converges z) :
    z ∈ selected n k H b D C ↔ z ∈ selected n k 0 b D C := by
  have a : levels n k H b D C z = levels n k 0 b D C z := by
    ext s
    simp only [FluxSites.levels,mem_filter,busy,mid,flux,siteEq e,active,slab,rowEq e]
  simp only [selected,mem_filter,siteEq e,a]

theorem finiteHeight (B : ℕ) : ∃ H ≥ 2, ∀ x ≤ B, Converges x → Safe H x := by
  have one (x : ℕ) : ∃ H : ℕ, Converges x → Safe H x := by
    by_cases g : Converges x
    · obtain ⟨t,e⟩ := g
      exact ⟨(range (t+1)).sup (run x),fun _ => ⟨t,e,fun _ a =>
        le_sup (f:=run x) (mem_range.mpr (Nat.lt_succ_of_le a))⟩⟩
    exact ⟨0,fun h => (g h).elim⟩
  choose F f using one
  refine ⟨2+(range (B+1)).sup F,Nat.le_add_right ..,?_⟩
  intro x p h
  exact monoHeight ((le_sup (f:=F) (mem_range.mpr (Nat.lt_succ_of_le p))).trans
    (Nat.le_add_left ..)) (f x h)

def residual (n k b D C : ℕ) :=
  (selected n k 0 b D C).filter fun z => ¬Converges z

theorem stabilize (d : 20*k ≤ 100*n) (b D C : ℕ) :
    ∃ H ≥ 2, ∀ J ≥ H, selected n k J b D C = residual n k b D C := by
  obtain ⟨H,p,g⟩ := finiteHeight (2^b)
  refine ⟨H,p,?_⟩
  intro J u
  ext z
  constructor
  · intro a
    have X := sub _ _ _ _ _ _ a
    have y := (mem_Icc.mp (mem_filter.mp X).1).2
    have e : ¬Converges z := fun f => miss (p.trans u) d X (monoHeight u (g z y f))
    exact mem_filter.mpr ⟨(stable e).mp a,e⟩
  intro a
  obtain ⟨A,e⟩ := mem_filter.mp a
  exact (stable e).mpr A
#print axioms stabilize
end
end FluxHeight
