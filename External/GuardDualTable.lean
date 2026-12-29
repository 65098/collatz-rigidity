-- Lean 4.30.0-rc2. Keep the same witness for both arms.
import ForestDualTriple
import ForestDualRows
import GuardPackSpace
namespace GuardDualTable
open ForestGateFamily ForestGateUniversal ForestDualTriple ForestDualGate
open ForestDualWitness ForestDualPacking StripGateDual StripGatePixel CrossScale Clock24
open FloorVisits GateTest Classical Finset IslandPortGateDest
noncomputable section
def M (n : ℕ) := 6*(n+2)^6+1
structure Data (n : ℕ) where
  y : ℕ
  h : Fin (n+1) → ℕ
  m : Fin (n+1) → ℕ
  t : Fin (n+1) → ℕ
  z : Fin (n+1) → ℕ
  v : Fin (n+1) → ℕ

variable {n : ℕ}
def X (D : Data n) (j : Fin (n+1)) := prefixAt D.y (D.h j)
def o (D : Data n) (j : Fin (n+1)) := odds (X D j) (D.m j)
def p (D : Data n) (j : Fin (n+1)) := odds (X D j+1) (D.t j)
def first (D : Data n) (j : Fin (n+1)) := phase (D.h j) (bits n) (D.z j) (D.m j) (o D j)
def Ok (D : Data n) := Function.Injective D.h ∧ ∀ j,
  InBlock (D.h j) n ∧ X D j∈both (D.h j) ∧
  Landing (2^height n) (X D j) (D.z j) (D.m j) ∧
  Landing (2^height n) (X D j+1) (D.v j) (D.t j) ∧
  D.m j≤6*D.h j ∧ D.t j≤6*D.h j ∧ Converges (D.z j) ∧ ¬Converges (D.v j)
theorem read {T E V : Finset ℕ} (w : Witness n T E V) :
    ∃ D : Data n, Ok D ∧ ∀ j,D.z j∈T ∧ first D j∈E ∧ D.v j∈V := by
  obtain ⟨y,I,m,z,r,v,t,rfl,c,rfl,rfl,_,a,_⟩ := w
  let f := I.orderEmbOfFin c
  let D : Data n := ⟨y,f,m ∘ f,t ∘ f,z ∘ f,v ∘ f⟩
  have L (j) : f j∈I := I.orderEmbOfFin_mem c j
  refine ⟨D,⟨f.injective,?_⟩,fun j =>
    ⟨mem_image_of_mem z (L j),mem_image_of_mem (tags n y m z) (L j),mem_image_of_mem v (L j)⟩⟩
  intro j
  obtain ⟨g,b,l,⟨i,k,u,V,q,_,d,_,e,_⟩,s,h,B,_⟩ := a _ (L j)
  have eq := ForestGatePaths.time l q
  have ez := ForestGateFiber.unique l q
  rw [← eq] at d
  rw [← ez] at e
  exact ⟨g,b,l,s,d,h,e,B⟩

def apart (D F : Data n) := ∀ j k,
  dest n (D.z j)≠dest n (F.z k) ∧ first D j≠first F k ∧ D.v j≠F.v k
theorem table {N : ℕ} (w : Triple n N) :
    ∃ D : ℕ → Data n, (∀ i<N, Ok (D i)) ∧ ∀ i<N,∀ k<N,i≠k → apart (D i) (D k) := by
  obtain ⟨f,g,k,a,b⟩ := w
  letI : Nonempty (Data n) := ⟨⟨0,0,0,0,0,0⟩⟩
  choose! D R using fun i v => read (a i v).2.2.2.2.2.2
  refine ⟨D,fun i v => (R i v).1,?_⟩
  intro i u j v h l m
  obtain ⟨A,B,C⟩ := b i u j v h
  obtain ⟨x,y,z⟩ := (R i u).2 l
  obtain ⟨X,Y,Z⟩ := (R j v).2 m
  exact ⟨fun e => disjoint_left.mp A (mem_image_of_mem _ x) (e.symm ▸ mem_image_of_mem _ X),
    fun e => disjoint_left.mp B y (e.symm ▸ Y),fun e => disjoint_left.mp C z (e.symm ▸ Z)⟩
#print axioms table
end
end GuardDualTable
