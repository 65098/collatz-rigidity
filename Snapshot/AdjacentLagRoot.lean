-- Lean 4.19 / 4.30.0-rc2. A root-dependent lower bound for the shifted clock.
import AdjacentLagWindow
import GuardTreeTest
namespace AdjacentLagRoot
open AdjacentLagWindow CrossScale Clock24 GuardSparse GuardSwitch GuardTwo GateTest
open SummitResidue

theorem endpoint {z d r : Nat} (h : Large z d) (v : odds z d≤r) :
    2^r*run z d<3^(r+1) := by
  have q : 2^odds z d*run z d<3^(odds z d+1) := by
    unfold Large at h
    obtain ⟨a,e,w⟩ := RealWindow.offset z d
    have l : 2^d*run z d<3*a := by omega
    have t := Nat.mul_lt_mul_of_pos_left l (Nat.two_pow_pos (odds z d))
    rw [Nat.mul_left_comm _ (2^d),Nat.mul_left_comm _ 3] at t
    rw [Nat.mul_add] at w
    apply Nat.lt_of_mul_lt_mul_left (a:=2^d)
    rw [Nat.pow_succ',Nat.mul_comm (2^d) (3*_ ),Nat.mul_assoc]
    omega
  have b := Nat.mul_lt_mul_of_pos_left q (Nat.two_pow_pos (r-odds z d))
  rw [← Nat.mul_assoc,← Nat.pow_add,Nat.sub_add_cancel v] at b
  have f := Nat.lt_of_lt_of_le b (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_left (by decide : 2≤3) (r-odds z d)))
  rwa [← Nat.pow_add,show r-odds z d+(odds z d+1)=r+1 by omega] at f

theorem smallEnd {x d L : Nat} (p : 4≤x) (b : 2^L≤x) (h : Lag x d) :
    2^(d+1-L)*run x d<3^(d+1-L+1) := by
  rcases eitherSide p h with ⟨_,t⟩|⟨_,t⟩
  · have := scarce b t
    exact endpoint t (by omega)
  · have := scarce (by omega : 2^L≤x+1) t
    rw [h]
    exact endpoint t (by omega)

def left (a : Nat) := 6*((a+1)/4)-2

theorem delayed {a d : Nat} (g : Candidates a) (h : Lag (left a) d) :
    a.log2<d ∧ a<6*3^(d+1-a.log2) := by
  have c := g.1
  unfold Four at c
  have p : 4≤left a := by unfold left;omega
  have u : a%3≠0 := by omega
  have v : a≤left a := by unfold left;omega
  have l := Nat.le_trans (Nat.log2_self_le (by omega : a≠0)) v
  have k := (floor p l h).1
  have e : left a+1=T a := by unfold left T;split <;> omega
  have high : a≤run a a.log2 := Nat.le_of_not_gt fun w =>
    g.2 _ w (GateTest.unit a a.log2 u) 0 (by omega) a.log2 (Nat.le_refl _) rfl
  have link : run (run a a.log2) (d+2-a.log2)=run (left a) d := by
    rw [← shifted,Nat.add_sub_of_le (by omega),show d+2=1+(d+1) by omega,shifted,h,e];rfl
  have j := OddCharge.ordered (run a a.log2) (d+2-a.log2)
  unfold OddCharge.base OddCharge.top at j
  rw [link] at j
  have y : a≤2^(d+2-a.log2)*run (left a) d :=
    Nat.le_trans high (Nat.le_trans (Nat.le_mul_of_pos_left _
      (Nat.pow_pos (by decide : 0<3))) j)
  have z := smallEnd p l h
  rw [show d+2-a.log2=d+1-a.log2+1 by omega,Nat.pow_succ',Nat.mul_assoc] at y
  rw [Nat.pow_succ'] at z
  exact ⟨k,by omega⟩

theorem short {a D : Nat} (g : Candidates a) (l : 6*3^(D+1-a.log2)≤a) :
    (∃ d≤D, ∃ δ, (δ=0 ∨ δ=1) ∧ run (left a) d=run (left a+1) (d+δ)) ↔
      run (left a) D=run (left a+1) D := by
  constructor
  · rintro ⟨d,b,δ,t,p⟩
    rcases t with rfl|rfl
    · have e := nested p (D-d)
      rwa [Nat.add_sub_of_le b] at e
    · have z := (delayed g p).2
      have := Nat.mul_le_mul_left 6 (Nat.pow_le_pow_right (by decide : 0<3)
        (show d+1-a.log2≤D+1-a.log2 by omega))
      omega
  · exact fun v => ⟨D,Nat.le_refl _,0,.inl rfl,v⟩

-- A lag-1 certificate cannot be lifted even once at fixed depth.
theorem noLift (x d k : Nat) (b : 0<k) (p : 4≤x) :
    ¬Early d (x+2^d*k) := by
  rintro ⟨j,l,h⟩
  have u : 2^d≤2^d*k := Nat.le_mul_of_pos_right _ b
  have := (floor (by omega) (by omega : 2^d≤x+2^d*k) h).1
  omega

theorem test {x d : Nat} (p : 4≤x) (b : 2^d≤x) :
    (∃ j≤d, ∃ δ, (δ=0 ∨ δ=1) ∧ run x j=run (x+1) (j+δ)) ↔
      ¬SummitResidue.Bad d (x%2^d) := by
  rw [← SummitSlice.adjacent b,Classical.not_not]
  constructor
  · rintro ⟨j,t,δ,u,h⟩
    rcases u with rfl|rfl
    · have e := nested h (d-j)
      rwa [Nat.add_sub_of_le t] at e
    · exact False.elim (Nat.not_le_of_gt (floor p b h).1 t)
  · exact fun h => ⟨d,Nat.le_refl _,0,.inl rfl,h⟩

set_option maxRecDepth 65536 in
theorem needsLag :
    Candidates 239 ∧ Lag (left 239) 32 ∧ ¬Early 31 (left 239) ∧
      ∀ t, run (left 239) t≠run (left 239+1) t := by
  have g : Candidates 239 := ⟨by unfold Four;decide,GuardSparse.restrict (GuardTreeTest.verify 239 7 (by decide +kernel))
    (Nat.le_of_lt_succ ((Nat.log2_lt (by decide : 239≠0)).mpr (by decide : 239<2^8)))⟩
  have l : Lag (left 239) 32 := by unfold Lag;decide +kernel
  refine ⟨g,l,?_,fun _ q => exclusive (by decide) l q⟩
  rintro ⟨j,p,u⟩
  have w : run (left 239) 31=run (left 239+1) 32 := by
    have e : run (left 239) (j+(31-j))=run (left 239+1) (j+1+(31-j)) := by
      rw [shifted,shifted (left 239+1),u]
    rwa [Nat.add_sub_of_le p,show j+1+(31-j)=32 by omega] at e
  exact (by decide +kernel : run (left 239) 31≠run (left 239+1) 32) w
#print axioms endpoint
#print axioms delayed
#print axioms short
#print axioms test
#print axioms needsLag
end AdjacentLagRoot
