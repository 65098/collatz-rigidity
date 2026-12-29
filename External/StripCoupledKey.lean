-- Lean 4.30.0-rc2. Independent finite control on original adjacent sources.
import StripCoupledApart
namespace StripCoupledKey
open Clock24 CrossScale GateTest FloorVisits Finset Classical StripPrice GuardClockTail
noncomputable section
variable {j x y u v a b t m n i : ℕ}

open StripCoupledBase
theorem box (h : t/2^(320*j)=v/2^(320*j)) (a : ℕ) :
    X j t+a≤X j v+a+2^(360*j) := by
  have z := Nat.mod_add_div t (2^(320*j))
  rw [h] at z
  have w := Nat.mod_add_div v (2^(320*j))
  have c := Nat.mod_lt t (Nat.two_pow_pos (320*j))
  have q := Nat.mul_le_mul_left (2^(40*j)) (show t≤v+2^(320*j) by omega)
  rw [mul_add,←pow_add,show 40*j+320*j=360*j by omega] at q
  unfold X;omega

def stop (j a t m : ℕ) := m≤1840*j ∧
    Landing (2^(3640*j)) (X j t+a) (run (X j t+a) m) m

abbrev Cell (j : ℕ) := Fin (2^j) × Fin (2^j) × Fin (2^j)
abbrev Code (j : ℕ) := Fin (2^(1480*j)) × Cell j × Cell j
def bit (j x : ℕ) : Fin (2^j) := ⟨x%2^j,Nat.mod_lt _ (Nat.two_pow_pos j)⟩
def slot (j a t m : ℕ) : Cell j :=
  (bit j m,bit j (odds (X j t+a) m),bit j (run (X j t+a) m))
def key (j t l r : ℕ) : Code j :=
  (bit (1480*j) (t/2^(320*j)),slot j 0 t l,slot j 1 t r)

theorem size (j : ℕ) : Fintype.card (Code j)=2^(1486*j) := by
  simp only [Code,Cell,Fintype.card_prod,Fintype.card_fin,←pow_add]
  congr 1;omega

theorem short (p : 256≤j) (l : stop j a t m) (r : stop j a v m)
    (h : t/2^(320*j)=v/2^(320*j)) (b : odds (X j t+a) m=odds (X j v+a) m) :
    run (X j t+a) m < run (X j v+a) m+2^j := by
  have i : 2^(4000*j)≤X j v+a := by unfold X;omega
  have w := GuardPackSpace.window l.2 b r.2 rfl i (box h a)
  rw [show 3640*j+360*j-4000*j=0 by omega,pow_zero] at w
  have := little p
  have := (ForestGateFiber.oddCount (X j v+a) m).trans r.1
  omega

theorem decode (p : 256≤j) (h : t/2^(320*j)=v/2^(320*j))
    (l : stop j a t m) (r : stop j a v n) (e : slot j a t m=slot j a v n) :
    m=n ∧ odds (X j t+a) m=odds (X j v+a) n ∧ run (X j t+a) m=run (X j v+a) n := by
  have t0 := little p
  have b (x y : ℕ) (w : bit j x=bit j y) (l : x≤1840*j) (r : y≤1840*j) : x=y := by
    have h : x%2^j=y%2^j := congrArg Fin.val w
    rwa [Nat.mod_eq_of_lt (by omega : x<2^j),Nat.mod_eq_of_lt (by omega : y<2^j)] at h
  obtain ⟨a0,c,d⟩ := (show bit j m=bit j n ∧
      bit j (odds (X j t+a) m)=bit j (odds (X j v+a) n) ∧
      bit j (run (X j t+a) m)=bit j (run (X j v+a) n) from by simpa only [slot,Prod.mk.injEq] using e)
  obtain rfl := b _ _ a0 l.1 r.1
  have U := b _ _ c ((ForestGateFiber.oddCount ..).trans l.1) ((ForestGateFiber.oddCount ..).trans r.1)
  have M : run (X j t+a) m%2^j=run (X j v+a) m%2^j := congrArg Fin.val d
  have w := short p l r h U
  have y := short p r l h.symm U.symm
  refine ⟨rfl,U,?_⟩
  have z := Nat.mod_add_div (run (X j t+a) m) (2^j)
  rw [M] at z
  have g := Nat.mod_add_div (run (X j v+a) m) (2^j)
  rcases lt_trichotomy (run (X j t+a) m/2^j) (run (X j v+a) m/2^j) with o|o|o
  · have B := Nat.mul_le_mul_left (2^j) (Nat.succ_le_of_lt o);rw [Nat.mul_succ] at B;omega
  · rw [o] at z;omega
  have B := Nat.mul_le_mul_left (2^j) (Nat.succ_le_of_lt o);rw [Nat.mul_succ] at B;omega
#print axioms size
#print axioms decode
end
end StripCoupledKey
