-- Lean 4.30.0-rc2. A common source window and an output interval, with no edge exclusion.
import GuardLinkTopZoom
namespace GuardLinkTopCells
open ForestGateFamily GuardDualTable GuardDualFuture StripPoolAfter StripNearTest
open FloorVisits CrossScale Clock24 StripPreSpan Finset StripPoolVisit GuardLinkTopWindow GuardLinkTopPair
open GuardLinkTopZoom
variable {n x y z v t u l m D b : ℕ} {U : Finset ℕ}
def VisitCell (n : ℕ) (U : Finset ℕ) (z b k : ℕ) :=
  ∃ x t l : ℕ, Landing (2^height n) x z t ∧ t≤M n ∧ 2^l*x∈U ∧ odds x t/(b+1)=k
theorem close {x y : ℕ} (e : x/(b+1)=y/(b+1)) : y-x≤b := by
  have u := Nat.mod_add_div x (b+1)
  rw [e] at u
  have := Nat.mod_add_div y (b+1)
  have := Nat.mod_lt y (by omega : 0<b+1)
  omega
theorem unique (a : 2^128≤n) (Q : 3^b*(D+margin n)≤2^(height n-1)) (g : wide n U)
    (s : Strong n z v) (Z : z∈shell n) (V : v∈shell n)
    (w : z≤v+D) (w' : v≤z+D) {k : ℕ} (e : VisitCell n U z b k) (f : VisitCell n U v b k) :
    False := by
  obtain ⟨x,t,l,L,A,G,p⟩ := e
  obtain ⟨y,u,m,R,B,H,q⟩ := f
  rcases lt_trichotomy (t+l) (u+m) with h|h|h
  · have r := zoom a Z V L R A B (g _ G _ H) w' w h
    exact r.not_ge ((Nat.mul_le_mul_right _ ((min_le_right _ _).trans
      (Nat.pow_le_pow_right (by decide) (close (p.trans q.symm))))).trans Q)
  · exact noTime a s Z V L R A B (g _ G _ H) h
  have r := zoom a V Z R L B A (g _ H _ G) w w' h
  exact r.not_ge ((Nat.mul_le_mul_right _ ((min_le_right _ _).trans
    (Nat.pow_le_pow_right (by decide) (close (q.trans p.symm))))).trans Q)

def chunk (n : ℕ) := 17*(height n/54-1)
def diameter (n : ℕ) := 2^(height n/2)
theorem sizes (a : 2^128≤n) :
    3^chunk n*(diameter n+margin n)≤2^(height n-1) ∧ M n<191*(chunk n+1) := by
  have r := GuardLinkFlowAvoid.high a
  constructor
  · have h : margin n<2^(height n/2) :=
      (room a).trans_le (Nat.pow_le_pow_right (by decide) (by unfold g;omega))
    have v : diameter n+margin n≤2^(height n/2+1) := by unfold diameter;rw [pow_succ];omega
    have l : 3^chunk n≤2^(27*(height n/54-1)) := by
      unfold chunk
      rw [pow_mul,pow_mul]
      exact Nat.pow_le_pow_left (by decide) _
    apply (Nat.mul_le_mul l v).trans
    rw [←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have u : 100000*(n+2)^6≤100001*(n+1)^6 := by
    have L : 100000000≤n := by omega
    clear a r
    obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le L
    ring_nf;omega
  unfold M chunk height
  unfold height at r
  omega
#print axioms unique
#print axioms sizes
end GuardLinkTopCells
