-- Lean 4.30.0-rc2. Relative times and odd counts from truncated endpoints.
import StripSpan
import StripAllScales
import IslandPortGap
namespace StripTiles
open StripClock StripClockCost StripAllScales GuardClockReuse IslandPortCharge
open IslandLadderLog IslandPortStamp Clock24 Real

def tile (n K y : ℕ) := y / 2^(n-(3*K+1))
def Exact (h n y z : ℕ) (u v : ℤ) :=
  ∃ x i j, x<2*2^h ∧ keep h x ∧ i≤6*h ∧ j≤6*h ∧
    Cell h (step h) (h-(n+step h)) ((h-n).sqrt^2) 0 y i x ∧
    Cell h (step h) (h-(n+step h)) ((h-n).sqrt^2) 1 z j x ∧
    u=(i:ℤ)-j ∧ v=(odds (x+1) j:ℤ)-odds x i

theorem labeled {h n y z : ℕ} (e : NormalEdge h n y z) : ∃ u v, Exact h n y z u v := by
  obtain ⟨x,l,g,⟨i,b,p⟩,⟨j,c,q⟩,_⟩ := e
  exact ⟨_,_,x,i,j,l,g,b,c,p,q,rfl,rfl⟩

theorem data {h n K y z : ℕ} {u v : ℤ}
    (p : Fits h n) (g : Exact h n y z u v) (o : step h≤K) (l : 7*K≤n) :
    Bin n y ∧ Bin n z ∧ Stamp K y z u v ∧ u.natAbs≤span h := by
  obtain ⟨x,i,j,m,s,a,b,e,f,rfl,rfl⟩ := g
  have r := p.2.1
  have w := p.2.2
  have k : 3≤step h := by unfold step;omega
  have q := p.1.2.trans (Nat.pow_le_pow_right (by decide : 0<2) (show step h≤n by omega))
  have t : h-(n+step h)+step h+n=h := by omega
  have i1 := s.1.1.1
  have X : Bin n y := by
    rw [← e.2.2.2]
    exact position e.2.2.1 t (by omega) (by rw [pow_succ'];omega) (a.trans q)
  have Y : Bin n z := by
    rw [← f.2.2.2]
    exact position f.2.2.1 t (by omega) (by rw [pow_succ'];omega) (b.trans q)
  have le := Nat.pow_le_pow_right (by decide : 0<2) l
  have A := place (by omega : 0<step h) e.2.1 (fun x => s.2 (.inl x)) (by omega) e.2.2.1
  have B := place (by omega : 0<step h) f.2.1 (fun x => s.2 (.inr x)) (by omega) f.2.2.1
  exact ⟨X,Y,IslandPortReuse.common (by omega) o (le.trans X.1) (le.trans Y.1)
    k p.1.2 a b e f, by have := gap A B;have := gap B A;omega⟩

theorem logClose {n K y z : ℕ} (l : 3*K+1≤n)
    (a : Bin n y) (b : Bin n z) (t : tile n K y=tile n K z) :
    |log y-log z|≤1/(2:ℝ)^(3*K) := by
  let D := 2^(n-(3*K+1))
  have r : D*2^(3*K)*2 = 2^n := by
    unfold D;rw [← pow_add,← pow_succ];congr 1;omega
  have m (i : ℕ) (g : Bin n i) : (D:ℝ)*2^(3*K)≤ i := by
    have u := r.le.trans g.1
    rw [mul_comm 2 i] at u
    exact_mod_cast Nat.le_of_mul_le_mul_right u (by decide : 0<2)
  have p (i : ℕ) (g : Bin n i) : (0:ℝ)< i := by
    have := Nat.two_pow_pos n; have := g.1
    exact_mod_cast (by omega : 0< i)
  apply err (by positivity) (p _ a) (p _ b) (m _ a) (m _ b)
  change y/D=z/D at t
  have v : 0<D := Nat.two_pow_pos _
  have u := Nat.mod_add_div y D
  have w := Nat.mod_add_div z D
  rw [t] at u
  have := Nat.mod_lt y v
  have := Nat.mod_lt z v
  rw [abs_sub_le_iff]
  constructor <;> rw [sub_le_iff_le_add] <;> exact_mod_cast (by omega)

theorem same {h H n K y z Y Z : ℕ} {u v U V : ℤ}
    (p : Fits h n) (q : Fits H n) (s : Exact h n y z u v) (t : Exact H n Y Z U V)
    (o : step h≤K) (O : step H≤K) (l : 7*K≤n) (b : 4≤K)
    (a : span h+span H≤2*K)
    (e : tile n K y=tile n K Y) (f : tile n K z=tile n K Z) :
    u=U ∧ v=V := by
  obtain ⟨A,B,⟨i,j⟩,m⟩ := data p s o l
  obtain ⟨C,D,⟨r,w⟩,M⟩ := data q t O l
  have c := logClose (by omega) A C e
  have d := logClose (by omega) B D f
  have g : IslandPortCycle.Delta K 2 (U-u) (V-v) := by
    constructor
    · have x : |V-v|≤2*(2:ℤ)*2^K := by rw [abs_le] at i r ⊢;omega
      exact_mod_cast x
    rw [abs_le] at j w c d ⊢
    push_cast
    rw [show (2:ℝ)*2/2^(3*K)=4*(1/2^(3*K):ℝ) by ring]
    constructor <;> linarith
  have r := Nat.pow_le_pow_right (by decide : 0<2) b
  have j := IslandPortGap.gap g (by omega) (by omega)
  omega

def bits (h : ℕ) := span h + step h

theorem half {h y z Y Z : ℕ} {u v U V : ℤ} (l : 2^128≤h)
    (s : Exact h (h/2) y z u v) (t : Exact h (h/2) Y Z U V)
    (e : tile (h/2) (bits h) y=tile (h/2) (bits h) Y)
    (f : tile (h/2) (bits h) z=tile (h/2) (bits h) Z) :
    u=U ∧ v=V := by
  have a := (StripSpan.half l).1
  have b := StripSpan.small l
  have j : 4≤step h := by unfold step;omega
  unfold bits at e f
  exact same a a s t (by omega) (by omega) (by omega) (by omega) (by omega) e f

#print axioms data
#print axioms same
#print axioms half
end StripTiles
