-- Lean 4.30.0-rc2. Independent finite control on original adjacent sources.
import StripCoupledGroup
namespace StripCoupledNested
open Clock24 CrossScale GateTest FloorVisits Finset Classical StripPrice GuardClockTail
noncomputable section
variable {j x y u v a b t m n i : ℕ}

open StripCoupledWide StripCoupledGuard StripCoupledGroup
open StripCoupledDual (Cell slot bit)
theorem box {L : ℕ} (h : t/2^(L)=v/2^(L)) (a : ℕ) :
    X j t+a≤X j v+a+2^(4*j+L) := by
  have z := Nat.mod_add_div t (2^(L))
  rw [h] at z
  have w := Nat.mod_add_div v (2^(L))
  have c := Nat.mod_lt t (Nat.two_pow_pos (L))
  have q := Nat.mul_le_mul_left (2^(4*j)) (show t≤v+2^(L) by omega)
  rw [mul_add,←pow_add,show 4*j+L=4*j+L by omega] at q
  unfold X;omega

def stop (H j a t m : ℕ) := m≤40000*j ∧
    Landing (2^(H)) (X j t+a) (run (X j t+a) m) m

theorem short {H L : ℕ} (hl : H+4*j+L≤40000*j) (p : 2^48≤j) (l : stop H j a t m) (r : stop H j a v m)
    (h : t/2^(L)=v/2^(L)) (b : odds (X j t+a) m=odds (X j v+a) m) :
    run (X j t+a) m < run (X j v+a) m+2^j := by
  have i : 2^(40000*j)≤X j v+a := by unfold X;omega
  have w := GuardPackSpace.window l.2 b r.2 rfl i (box h a)
  rw [show H+(4*j+L)-40000*j=0 by omega,pow_zero] at w
  have := room p
  have := (ForestGateFiber.oddCount (X j v+a) m).trans r.1
  omega

theorem decode {H L : ℕ} (hl : H+4*j+L≤40000*j) (p : 2^48≤j) (h : t/2^(L)=v/2^(L))
    (l : stop H j a t m) (r : stop H j a v n) (e : slot j a t m=slot j a v n) :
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
  have w := short hl p l r h U
  have y := short hl p r l h.symm U.symm
  refine ⟨rfl,U,?_⟩
  have z := Nat.mod_add_div (run (X j t+a) m) (2^j)
  rw [M] at z
  have g := Nat.mod_add_div (run (X j v+a) m) (2^j)
  rcases lt_trichotomy (run (X j t+a) m/2^j) (run (X j v+a) m/2^j) with o|o|o
  · have B := Nat.mul_le_mul_left (2^j) (Nat.succ_le_of_lt o);rw [Nat.mul_succ] at B;omega
  · rw [o] at z;omega
  have B := Nat.mul_le_mul_left (2^j) (Nat.succ_le_of_lt o);rw [Nat.mul_succ] at B;omega


abbrev Code (j : ℕ) := Fin (2^(4680*j)) × Cell j × Cell j
def key (j t l r : ℕ) : Code j :=
  (bit (4680*j) (t/2^(3596*j)),slot j 0 t l,slot j 1 t r)

theorem size (j : ℕ) : Fintype.card (Code j)=2^(4686*j) := by
  simp only [Code,Cell,Fintype.card_prod,Fintype.card_fin,←pow_add]
  congr 1;omega

theorem budget {u : ℕ} (p : 2^48≤j) {V : Finset ℕ} (_s : V⊆pool j)
    (l : 2^(4686*j+u)<V.card) (w : Common j (31720*j) V)
    (b : ∀ i∈V,∀ k∈V,i/2^(8276*j)=k/2^(8276*j)) :
    ∃ U⊆V,2^(u)<U.card ∧ Common j (36400*j) U := by
  have A (a : ℕ) (l : a≤1) (i : ℕ) (I : i∈V) : ∃ m,stop (36400*j) j a i m := by
    obtain ⟨u,g,z,_,r⟩ := w a l
    have u0 := (r i I).1
    have y : run (X j i+a) u≤2^(36400*j) := by
      rw [u0.1]
      exact u0.2.1.trans (Nat.pow_le_pow_right (by decide) (by omega))
    obtain ⟨m,i,g0⟩ := FloorUnion.least (P:=fun k => run (X j i+a) k≤2^(36400*j)) ⟨u,y⟩
    exact ⟨m,(g0 u y).trans g,rfl,i,fun k t => lt_of_not_ge fun e => t.not_ge (g0 k e)⟩
  choose! M H using A
  let F := fun i => key j i (M 0 i) (M 1 i)
  have price : Fintype.card (Code j)*2^(u)<V.card := by
    rw [size,←pow_add]
    exact l
  obtain ⟨S,g,m,d⟩ := pick F price
  have eq (i) (I : i∈S) (k) (K : k∈S) : i/2^(3596*j)=k/2^(3596*j) := by
    have v : (i/2^(3596*j))%2^(4680*j)=(k/2^(3596*j))%2^(4680*j) :=
      congrArg (fun z : Code j => z.1.val) (d i I k K)
    have c := b i (g I) k (g K)
    have e := Nat.mod_add_div (i/2^(3596*j)) (2^(4680*j))
    have f := Nat.mod_add_div (k/2^(3596*j)) (2^(4680*j))
    rw [v,Nat.div_div_eq_div_mul,←pow_add,show 3596*j+4680*j=8276*j by omega,c] at e
    rw [Nat.div_div_eq_div_mul,←pow_add,show 3596*j+4680*j=8276*j by omega] at f
    exact e.symm.trans f
  refine ⟨S,g,m,?_⟩
  obtain ⟨k,K⟩ := card_pos.mp ((Nat.two_pow_pos _).trans m)
  intro a l
  refine ⟨M a k,(H a l k (g K)).1,run (X j k+a) (M a k),odds (X j k+a) (M a k),?_⟩
  intro i I
  have h := H a l i (g I)
  have c : slot j a i (M a i)=slot j a k (M a k) := by
    rcases show a=0 ∨ a=1 by omega with rfl|rfl
    · exact congrArg (fun v : Code j => v.2.1) (d i I k K)
    exact congrArg (fun v : Code j => v.2.2) (d i I k K)
  obtain ⟨r,y,z⟩ := decode (by omega : 36400*j+4*j+3596*j≤40000*j) p (eq i I k K) h (H a l k (g K)) c
  exact ⟨⟨by rw [r] at z; exact z,(H a l k (g K)).2.2.1,fun v u => h.2.2.2 v (u.trans_eq r.symm)⟩,by rw [r] at y; exact y⟩


theorem high (p : 2^48≤j) {V : Finset ℕ} (_s : V⊆pool j)
    (l : 2^(8268*j)<V.card) (w : Common j (31720*j) V)
    (b : ∀ i∈V,∀ k∈V,i/2^(8276*j)=k/2^(8276*j)) :
    ∃ U⊆V,2^(3582*j)<U.card ∧ Common j (36400*j) U := by
  exact budget p _s (by rw [show 4686*j+3582*j=8268*j by omega];exact l) w b

theorem nested (p : 2^48≤j) :
    ∃ V⊆pool j,2^(8268*j)<V.card ∧ Common j (31720*j) V ∧
      Avoid j V ∧ Late j V ∧ ∃ U⊆V,2^(3582*j)<U.card ∧ Common j (36400*j) U := by
  obtain ⟨V,s,l,w,d0,r0,b⟩ := many p
  exact ⟨V,s,l,w,d0,r0,high p s l w b⟩
#print axioms high
#print axioms nested
end
end StripCoupledNested
