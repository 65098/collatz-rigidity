-- Lean 4.30.0-rc2. Independent finite control on original adjacent sources.
import StripCoupledGuard
namespace StripCoupledDual
open Clock24 CrossScale GateTest FloorVisits Finset Classical StripPrice GuardClockTail
noncomputable section
variable {j x y u v a b t m n i : ℕ}

open StripCoupledWide StripCoupledGuard
theorem skew (p : 2^48≤j) (s : t∈pool j) (d : v∈pool j)
    (b : 0< i) (e : i≤40000*j) : odds (X j t) i<odds (X j v+1) i := by
  have l : odds (X j t) (4*j)=0 := by
    rw [X,show 2^(40000*j)+2^(4*j)*t=0+2^(4*j)*(2^(39996*j)+t) by
      rw [mul_add,←pow_add,show 4*j+39996*j=40000*j by omega];omega,
      (DeepFork.shadow ..).1,(ExplicitStart.zeroPair _).2]
  have r : odds (X j v+1) (4*j)=2*j := by
    rw [X,show 2^(40000*j)+2^(4*j)*v+1=1+2^(4*j)*(2^(39996*j)+v) by
      rw [mul_add,←pow_add,show 4*j+39996*j=40000*j by omega];omega,(DeepFork.shadow ..).1,
      show 4*j=2*(2*j) by omega,(ExplicitStart.onePair _).2]
  by_cases q : i≤4*j
  · have a := ChargeLanding.splitOdds (X j t) i (4*j-i)
    rw [Nat.add_sub_of_le q] at a
    have w := ChargeLanding.splitOdds (X j v+1) 1 (i-1)
    rw [Nat.add_sub_of_le b,odds.eq_2 _ 0,run,odds] at w
    have t0 : X j v%2=0 := by
      rw [X,show 40000*j=40000*j-1+1 by omega,show 4*j=4*j-1+1 by omega,
        pow_succ',pow_succ',mul_assoc];omega
    omega
  have a := regular s (by decide : 0≤1)
  have w := regular d (by decide : 1≤1)
  rw [Nat.add_zero] at a
  unfold StripMany.Normal StripNoise.deviant at a w
  push Not at a w
  have A := a (i-4*j) (by omega)
  have D := w (i-4*j) (by omega)
  have U := ChargeLanding.splitOdds (X j t) (4*j) (i-4*j)
  have V := ChargeLanding.splitOdds (X j v+1) (4*j) (i-4*j)
  rw [Nat.add_sub_of_le (by omega : 4*j≤ i)] at U V
  have := slim p
  omega

theorem arrive (p : 2^48≤j) (s : t∈pool j) (c : a≤1) :
    ∃ m≤40000*j,Landing (2^(31720*j)) (X j t+a) (run (X j t+a) m) m := by
  let z := X j t+a
  have r := last p s c
  have e : z≤2^(40000*j+1) := by
    have := (init c ((StripInterval.normal s).1)).2.1
    rw [pow_succ];unfold z;omega
  have y : ∃ i≤40000*j,run z i≤2^(31720*j) := by
    by_contra! n
    have w : GuardDualFuture.High 1 z (40000*j) := by
      intro i u
      have := room p
      have q := Nat.pow_le_pow_right (by decide : 0<2) (show j≤31720*j by omega)
      have := n i u.le;omega
    have g := GuardDualFuture.loss (by decide) w
    rw [one_mul] at g
    have h := g.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul r e))
    have i := Nat.mul_lt_mul_of_pos_left (n _ le_rfl) (Nat.two_pow_pos (40000*j))
    apply (i.trans_le h).not_ge
    rw [show (1:ℕ)+1=2^1 by decide,←pow_add,←pow_add,←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨u,l,r⟩ := y
  obtain ⟨m,i,g⟩ := FloorUnion.least (P:=fun i => run z i≤2^(31720*j)) ⟨u,r⟩
  exact ⟨m,(g u r).trans l,rfl,i,fun i w => lt_of_not_ge fun e => w.not_ge (g i e)⟩
theorem box (h : t/2^(8276*j)=v/2^(8276*j)) (a : ℕ) :
    X j t+a≤X j v+a+2^(8280*j) := by
  have z := Nat.mod_add_div t (2^(8276*j))
  rw [h] at z
  have w := Nat.mod_add_div v (2^(8276*j))
  have c := Nat.mod_lt t (Nat.two_pow_pos (8276*j))
  have q := Nat.mul_le_mul_left (2^(4*j)) (show t≤v+2^(8276*j) by omega)
  rw [mul_add,←pow_add,show 4*j+8276*j=8280*j by omega] at q
  unfold X;omega

def stop (j a t m : ℕ) := m≤40000*j ∧
    Landing (2^(31720*j)) (X j t+a) (run (X j t+a) m) m

abbrev Cell (j : ℕ) := Fin (2^j) × Fin (2^j) × Fin (2^j)
abbrev Code (j : ℕ) := Fin (2^(31720*j)) × Cell j × Cell j
def bit (j x : ℕ) : Fin (2^j) := ⟨x%2^j,Nat.mod_lt _ (Nat.two_pow_pos j)⟩
def slot (j a t m : ℕ) : Cell j :=
  (bit j m,bit j (odds (X j t+a) m),bit j (run (X j t+a) m))
def key (j t l r : ℕ) : Code j :=
  (bit (31720*j) (t/2^(8276*j)),slot j 0 t l,slot j 1 t r)

theorem size (j : ℕ) : Fintype.card (Code j)=2^(31726*j) := by
  simp only [Code,Cell,Fintype.card_prod,Fintype.card_fin,←pow_add]
  congr 1;omega

theorem short (p : 2^48≤j) (l : stop j a t m) (r : stop j a v m)
    (h : t/2^(8276*j)=v/2^(8276*j)) (b : odds (X j t+a) m=odds (X j v+a) m) :
    run (X j t+a) m < run (X j v+a) m+2^j := by
  have i : 2^(40000*j)≤X j v+a := by unfold X;omega
  have w := GuardPackSpace.window l.2 b r.2 rfl i (box h a)
  rw [show 31720*j+8280*j-40000*j=0 by omega,pow_zero] at w
  have := room p
  have := (ForestGateFiber.oddCount (X j v+a) m).trans r.1
  omega

theorem decode (p : 2^48≤j) (h : t/2^(8276*j)=v/2^(8276*j))
    (l : stop j a t m) (r : stop j a v n) (e : slot j a t m=slot j a v n) :
    m=n ∧ odds (X j t+a) m=odds (X j v+a) n ∧ run (X j t+a) m=run (X j v+a) n := by
  have t0 := room p
  have b (x y : ℕ) (w : bit j x=bit j y) (l : x≤40000*j) (r : y≤40000*j) : x=y := by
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

theorem apart (p : 2^48≤j) (s : t∈pool j) (d : v∈pool j)
    (h : t/2^(8276*j)=v/2^(8276*j))
    (a : m≤40000*j) (b : n≤40000*j) : run (X j t) m≠run (X j v+1) n := by
  have l := band p s (by decide : 0≤1)
  rw [add_zero] at l
  have r := band p d (by decide : 1≤1)
  have e0 := box h 0
  have e1 := box h.symm 0
  have v0 := Nat.pow_le_pow_right (by decide : 0<2) (show 8280*j+1≤10000*j by omega)
  rw [pow_succ] at v0
  have := Nat.two_pow_pos (8280*j)
  intro e
  have eq : m=n ∧ odds (X j t) m=odds (X j v+1) n := by
    rcases le_total m n with o|o
    · exact clock p l r o b (by omega) (by omega) e
    obtain ⟨i,y⟩ := clock p r l o a (by omega) (by omega) e.symm
    exact ⟨i.symm,y.symm⟩
  obtain ⟨rfl,g⟩ := eq
  rcases Nat.eq_zero_or_pos m with rfl|mp
  · rw [run,run,X,X,show 4*j=4*j-1+1 by omega,pow_succ' 2 (4*j-1),
      mul_assoc 2 _ t,mul_assoc 2 _ v] at e;omega
  exact (skew p s d mp a).ne g
#print axioms apart
#print axioms arrive
#print axioms decode
end
end StripCoupledDual
