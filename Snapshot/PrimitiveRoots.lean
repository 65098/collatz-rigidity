-- Lean 4.19.0 / 4.30.0-rc2
import FloorVisits
namespace PrimitiveRoots
open FloorUnion FloorBand FloorVisits OddCharge CrossScale Clock24 GateTest FoldShell WordCover
open Classical

def Bad (x : Nat) := 0<x ∧ x%3≠0 ∧ ¬Converges x
def Primitive (x : Nat) := Bad x ∧ ∀ y i, y%3≠0 → run y i=x → x≤y
noncomputable def tally (P : Nat → Prop) (N : Nat) := bill (fun i => bit (P i)) N

theorem sumCover (P Q : Nat → Prop) (R : Nat → Nat → Prop) (N M k : Nat)
    (hit : ∀ i<N, P i → ∃ j<M, Q j ∧ R j i)
    (budget : ∀ j<M, Q j → tally (R j) N ≤ k) :
    tally P N ≤ k*tally Q M := by
  have a : tally P N ≤ bill (fun i => bill (fun j => bit (Q j ∧ R j i)) M) N := by
    unfold tally
    apply HubVariance.mono
    intro i h
    by_cases u : P i
    · obtain ⟨j,r,e⟩ := hit i h u
      simp only [bit,if_pos u]
      clear hit budget
      induction M with
      | zero => omega
      | succ M ih =>
        rw [bill]
        by_cases t : j=M
        · subst j;simp [e]
        · have := ih (by omega);omega
    · simp [bit,u]
  rw [TripleAverage.swap (fun i j => bit (Q j ∧ R j i))] at a
  apply Nat.le_trans a
  unfold tally
  rw [← TripleAverage.scale]
  apply HubVariance.mono
  intro j t
  by_cases e : Q j
  · simpa only [e,true_and,bit,if_true,Nat.mul_one,tally] using budget j t e
  · simp [bit,e,Competition.empty]

theorem findPrimitive {x : Nat} (h : Bad x) :
    ∃ y, y≤x ∧ Primitive y ∧ ∃ j, run y j=x := by
  obtain ⟨y,⟨u,i,e⟩,g⟩ := least (P:=fun z => z%3≠0 ∧ ∃ j, run z j=x) ⟨x,h.2.1,0,rfl⟩
  refine ⟨y,g x ⟨h.2.1,0,rfl⟩,⟨⟨by omega,u,?_⟩,?_⟩,i,e⟩
  · intro c
    have z := (reach y i).mp c
    rw [e] at z
    exact h.2.2 z
  · intro a j t r
    exact g a ⟨t,j+i,by rw [shifted,r,e]⟩

theorem underlying (Y n N : Nat) :
    tally (fun x => Bad x ∧ Core Y n x) N ≤ n*tally Primitive N := by
  apply sumCover _ _ (fun j i => Hit Y n j i)
  · intro i t h
    obtain ⟨j,l,p,e⟩ := findPrimitive h.1
    exact ⟨j,by omega,p,h.2,e⟩
  · intro j _ _
    simpa [tally] using visits Y n j 0 N

-- An odd input before r halvings supplies a ternary unit with at most r choices.
def MapsTo (r z x : Nat) := ∃ i<r, ∃ v, x=2^i*v ∧ v%2=1 ∧ T v=z
theorem multiplicity (r z N : Nat) : tally (MapsTo r z) N ≤ r := by
  apply cover _ (fun i x => ∃ v, x=2^i*v ∧ v%2=1 ∧ T v=z)
  · exact fun _ _ h => h
  · intro i _ x _ y _ a b
    obtain ⟨v,e,o,g⟩ := a
    obtain ⟨w,f,p,h⟩ := b
    simp [T,o,p] at g h
    rw [e,f,show v=w by omega]

theorem strip (r x : Nat) : (∃ z, MapsTo r z x) ∨ ∃ u, x=2^r*u := by
  induction r with
  | zero => exact .inr ⟨x,by simp⟩
  | succ r ih =>
    rcases ih with ⟨z,i,l,p⟩|⟨u,e⟩
    · exact .inl ⟨z,i,by omega,p⟩
    · by_cases h : u%2=1
      · exact .inl ⟨T u,r,by omega,u,e,h,rfl⟩
      · exact .inr ⟨u/2,by rw [Nat.pow_succ,Nat.mul_assoc,← show u=2*(u/2) by omega,e]⟩

theorem halve (i v : Nat) : run (2^i*v) i=v := by
  induction i with
  | zero => simp [run]
  | succ i ih =>
    rw [Nat.pow_succ,Nat.mul_right_comm,Nat.mul_comm _ 2,Nat.add_comm i,shifted]
    have h (w : Nat) : run (2*w) 1=w := by simp [run,T]
    rw [h,ih]

theorem toUnits (d r : Nat) (h : r≤d) :
    sum live (2^d) (2^d) ≤ r*tally Bad (2^(d+2)) + 2^(d+1-r) := by
  let P := fun i => live (2^d+i)=1 ∧ ∃ z, MapsTo r z (2^d+i)
  let Q := fun i => ∃ u, 2^d+i=2^r*u
  have a : sum live (2^d) (2^d) ≤ tally P (2^d) + tally Q (2^d) := by
    unfold tally sum
    rw [← TripleAverage.add]
    apply HubVariance.mono
    intro i _
    have l : live (2^d+i)≤1 := by unfold live;split <;> omega
    by_cases t : live (2^d+i)=1
    · rcases strip r (2^d+i) with e|e
      · have v : P i := ⟨t,e⟩
        rw [show bit (P i)=1 by simp [bit,v]];omega
      · have v : Q i := e
        rw [show bit (Q i)=1 by simp [bit,v]];omega
    · omega
  apply Nat.le_trans a
  apply Nat.add_le_add
  · apply sumCover _ _ (fun j i => MapsTo r j (2^d+i))
    · intro i b g
      obtain ⟨v,z,l,lr,u,e,o,t⟩ := g
      have m := Nat.le_mul_of_pos_left u (Nat.pow_pos (by decide : 0<2) : 0<2^l)
      have j : z=(3*u+1)/2 := by rw [← t];simp [T,o]
      refine ⟨z,by rw [Nat.pow_succ,Nat.pow_succ];omega,⟨by omega,by omega,?_⟩,l,lr,u,e,o,t⟩
      intro conv
      have C : Converges (2^d+i) := by
        rw [e]
        apply (reach _ l).mpr
        rw [halve]
        exact CollatzResearch.fromStep _ (by rwa [t])
      have : live (2^d+i)=0 := by unfold live;exact if_pos C
      omega
    · intro j _ _
      apply cover _ (fun i x => ∃ v, 2^d+x=2^i*v ∧ v%2=1 ∧ T v=j)
      · exact fun _ _ e => e
      · rintro i _ x _ y _ ⟨v,e,o,g⟩ ⟨w,f,p,t⟩
        simp [T,o,p] at g t
        have : v=w := by omega
        subst w;omega
  · apply cover _ (fun u i => 2^d+i=2^r*u)
    · rintro i l ⟨u,e⟩
      refine ⟨u,?_,e⟩
      apply Nat.lt_of_mul_lt_mul_left (a:=2^r)
      rw [← Nat.pow_add,Nat.add_sub_of_le (by omega),Nat.pow_succ];omega
    · intro j _ i _ k _ a b;omega

-- The ordinary shell loss proof also works on the whole initial block.
theorem prefLoss (k d : Nat) (g : 9*k≤d) :
    20^k * tally (fun x => ¬Core (radius d k) (9*k) x) (2^d)
    ≤ 22*(19^k*2^d) := by
  let Y := radius d k
  have m := image Y 0 (2^d) (9*k) Y
  simp only [Nat.zero_add] at m
  have tail0 :
      20^k * bill (fun x => bit (5*k≤odds x (9*k))) (2^d) ≤ 19^k*2^d := by
    have h (b q : Nat) :
        20^k * sum (fun x => bit (5*k≤odds x (9*k))) b (q*2^(9*k)) ≤
        19^k * (q*2^(9*k)) := by
      induction q with
      | zero => simp [sum,bill]
      | succ q ih =>
        rw [Nat.succ_mul q,join,Nat.mul_add,Nat.mul_add]
        exact Nat.add_le_add ih (ReachSupport.ninths _ _ _ (.inr fun _ e => e))
    simpa only [← Nat.pow_add,Nat.sub_add_cancel g,sum,Nat.zero_add] using h 0 (2^(d-9*k))
  have a := Nat.le_trans (Nat.mul_le_mul_left (20^k) m) (radiusCost k d g)
  apply Nat.le_trans _ (Nat.le_trans (Nat.add_le_add a tail0) (by omega))
  rw [← Nat.mul_add]
  apply Nat.mul_le_mul_left
  unfold tally
  rw [← TripleAverage.add]
  apply HubVariance.mono
  intro i hi
  by_cases r : 5*k≤odds i (9*k)
  · simp [bit,r];split <;> split <;> omega
  · have v : i<2^(9*k)*2^(d+1-9*k) := by
      rw [← Nat.pow_add,Nat.add_sub_of_le (by omega),Nat.pow_succ];omega
    have b : run i (9*k)<Y :=
      Nat.lt_of_lt_of_le (ClockResidue.blockBound _ _ _ v)
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<3) (by omega)))
    unfold Core
    change bit (¬ (¬Below Y i ∧ run i (9*k)<Y)) ≤ _
    simp [b]

theorem many (c d : Nat) (p : 9*steps c≤d)
    (h : 2^d≤c*tally Bad (2^d)) :
    2^d ≤ (2*c*(9*steps c))*tally Primitive (2^d) := by
  let k := steps c
  let Y := radius d k
  let E := fun x => ¬Core Y (9*k) x
  have t : 4*c*tally E (2^d) ≤ 2^d := by
    have a := Nat.mul_le_mul_right (2^d) (decay k)
    have b := Nat.mul_le_mul_left (4*c) (prefLoss k d p)
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by decide : 0<20) : 0<20^k)
    rw [Nat.mul_left_comm]
    apply Nat.le_trans b
    rw [← Nat.mul_assoc (4*c)]
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0<19)
    rw [← Nat.mul_assoc 19,← Nat.mul_assoc 19,← Nat.mul_assoc 19 (20^k)]
    apply Nat.le_trans _ a
    rw [Nat.mul_assoc (k+19)]
    apply Nat.mul_le_mul_right
    unfold k steps;omega
  have a : tally Bad (2^d) ≤ 9*k*tally Primitive (2^d) + tally E (2^d) := by
    apply Nat.le_trans _ (Nat.add_le_add_right (underlying Y (9*k) (2^d)) _)
    unfold tally
    rw [← TripleAverage.add]
    apply HubVariance.mono
    intro i _
    unfold E
    by_cases e : Core Y (9*k) i <;> by_cases z : Bad i <;> simp [bit,e,z]
  have b := Nat.mul_le_mul_left c a
  rw [Nat.mul_add,← Nat.mul_assoc] at b
  rw [Nat.mul_assoc] at t
  rw [Nat.mul_assoc 2,Nat.mul_assoc 2]
  change 2^d ≤ 2*(c*(9*k)*tally Primitive (2^d))
  omega

def factor (c : Nat) := 8*c*(4*c)
def coeff (c : Nat) := 2*factor c*(9*steps (factor c))

theorem force (c d : Nat) (h : 2^d≤c*sum live (2^d) (2^d))
    (u : 4*c≤d) (p : 9*steps (factor c)≤d+2) :
    2^(d+2) ≤ coeff c*tally Primitive (2^(d+2)) := by
  apply many (factor c) (d+2) p
  have a := Nat.mul_le_mul_left c (toUnits d (4*c) u)
  have b := Nat.mul_le_mul_right (2^(d+1-4*c)) (Nat.le_of_lt (Nat.lt_two_pow_self (n:=4*c)))
  rw [← Nat.pow_add,Nat.add_sub_of_le (by omega),Nat.pow_succ] at b
  rw [Nat.mul_add,← Nat.mul_assoc] at a
  rw [Nat.mul_assoc] at b
  unfold factor
  rw [Nat.pow_succ,Nat.pow_succ,Nat.mul_assoc 8,Nat.mul_assoc 8]
  rw [show 2^(d+2)=2^d*2*2 by rw [Nat.pow_succ,Nat.pow_succ]] at a
  omega
#print axioms underlying
#print axioms force
end PrimitiveRoots

namespace PrimitiveRoots
open FloorUnion FloorBand FloorVisits OddCharge CrossScale Clock24 GateTest FoldShell WordCover
open Classical

def MinimalUnit (x : Nat) := x%3≠0 ∧ ∀ y i, y%3≠0 → run y i=x → x≤y
theorem sub {x : Nat} (p : Primitive x) : MinimalUnit x := ⟨p.1.2.1,p.2⟩

theorem noGrowth {x : Nat} (h : MinimalUnit x) (y i : Nat) (u : y%3≠0)
    (e : run y i=x) : 3^odds y i ≤ 2^i := by
  have a := h.2 y i u e
  have b := ordered y i
  unfold base top at b
  rw [e] at b
  exact Nat.le_of_mul_le_mul_right (Nat.le_trans b (Nat.mul_le_mul_left _ a)) (by omega : 0<y)

theorem common (Y n N : Nat) :
    tally (fun x => x%3≠0 ∧ Core Y n x) N ≤ n*tally MinimalUnit N := by
  apply sumCover _ _ (fun j i => Hit Y n j i)
  · intro i t h
    obtain ⟨j,⟨u,r,e⟩,g⟩ := least (P:=fun z => z%3≠0 ∧ ∃ k,run z k=i) ⟨i,h.1,0,rfl⟩
    have b := g _ ⟨h.1,0,rfl⟩
    refine ⟨j,by omega,⟨u,?_⟩,h.2,r,e⟩
    intro y k q f
    exact g _ ⟨q,k+r,by rw [shifted,f,e]⟩
  · intro j _ _
    simpa [tally] using visits Y n j 0 N

theorem units (N : Nat) : N≤2*tally (fun x => x%3≠0) N+1 := by
  unfold tally
  induction N using Nat.strongRecOn with
  | ind N ih =>
    match N with
    | 0 => omega
    | 1 => omega
    | n+2 =>
      have t := ih n (by omega)
      rw [bill,bill]
      simp only [bit]
      simp only [bit] at t
      split <;> split <;> omega

theorem plentiful (c d : Nat) (p : 9*steps c≤d)
    (h : 2^d≤c*tally (fun x => x%3≠0) (2^d)) :
    2^d ≤ (2*c*(9*steps c))*tally MinimalUnit (2^d) := by
  let k := steps c
  let Y := radius d k
  let E := fun x => ¬Core Y (9*k) x
  have t : 4*c*tally E (2^d) ≤ 2^d := by
    have a := Nat.mul_le_mul_right (2^d) (decay k)
    have b := Nat.mul_le_mul_left (4*c) (prefLoss k d p)
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by decide : 0<20) : 0<20^k)
    rw [Nat.mul_left_comm]
    apply Nat.le_trans b
    rw [← Nat.mul_assoc (4*c)]
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0<19)
    rw [← Nat.mul_assoc 19,← Nat.mul_assoc 19,← Nat.mul_assoc 19 (20^k)]
    apply Nat.le_trans _ a
    rw [Nat.mul_assoc (k+19)]
    apply Nat.mul_le_mul_right
    unfold k steps;omega
  have a : tally (fun x => x%3≠0) (2^d) ≤ 9*k*tally MinimalUnit (2^d) + tally E (2^d) := by
    apply Nat.le_trans _ (Nat.add_le_add_right (common Y (9*k) (2^d)) _)
    unfold tally
    rw [← TripleAverage.add]
    apply HubVariance.mono
    intro i _
    unfold E
    by_cases e : Core Y (9*k) i <;> by_cases z : i%3≠0 <;> simp [bit,e,z]
  have b := Nat.mul_le_mul_left c a
  rw [Nat.mul_add,← Nat.mul_assoc] at b
  rw [Nat.mul_assoc] at t
  rw [Nat.mul_assoc 2,Nat.mul_assoc 2]
  change 2^d ≤ 2*(c*(9*k)*tally MinimalUnit (2^d))
  omega


theorem unconditional (d : Nat) (p : 9*steps 3≤d) :
    2^d ≤ (2*3*(9*steps 3))*tally MinimalUnit (2^d) := by
  apply plentiful 3 d p
  have h := units (2^d)
  have t : 1<2^d := by
    apply Nat.lt_of_lt_of_le (show 1<2^1 by decide)
    apply Nat.pow_le_pow_right (by decide : 0<2)
    unfold steps at p;omega
  omega

#print axioms noGrowth
#print axioms unconditional
end PrimitiveRoots

namespace PrimitiveRoots
open FloorUnion FloorBand FloorVisits OddCharge CrossScale Clock24 GateTest FoldShell WordCover
open Classical

theorem units3 (N : Nat) : 2*N≤3*tally (fun x => x%3≠0) N+2 := by
  unfold tally
  induction N using Nat.strongRecOn with
  | ind N ih =>
    match N with
    | 0 => omega
    | 1 => omega
    | 2 => simp [bill,bit]
    | n+3 =>
      have t := ih n (by omega)
      rw [bill,bill,bill]
      simp only [bit] at t ⊢
      split <;> split <;> split <;> omega

theorem explicitBound (d : Nat) (g : 216≤d) :
    2^d ≤ 600*tally MinimalUnit (2^d) := by
  let Y := radius d 24
  let E := fun x => ¬Core Y 216 x
  have f : 20^24 * tally E (2^d) ≤
      20^24*(Y+Y*216) + 19^24*2^d := by
    have m := image Y 0 (2^d) 216 Y
    simp only [Nat.zero_add] at m
    have h (b q : Nat) :
        20^24 * sum (fun x => bit (120≤odds x 216)) b (q*2^216) ≤
        19^24 * (q*2^216) := by
      induction q with
      | zero => simp [sum,bill]
      | succ q ih =>
        rw [Nat.succ_mul q,join,Nat.mul_add,Nat.mul_add]
        exact Nat.add_le_add ih (ReachSupport.ninths 24 _ _ (.inr fun _ e => e))
    have a : 20^24 * tally (fun x => 120≤odds x 216) (2^d) ≤ 19^24*2^d := by
      simpa only [← Nat.pow_add,Nat.sub_add_cancel g,sum,Nat.zero_add,tally] using h 0 (2^(d-216))
    apply Nat.le_trans _ (Nat.add_le_add (Nat.mul_le_mul_left _ m) a)
    rw [← Nat.mul_add]
    apply Nat.mul_le_mul_left
    unfold tally
    rw [← TripleAverage.add]
    apply HubVariance.mono
    intro i hi
    by_cases r : 120≤odds i 216
    · simp [bit,r];split <;> split <;> omega
    · have v : i<2^216*2^(d+1-216) := by
        rw [← Nat.pow_add,Nat.add_sub_of_le (by omega),Nat.pow_succ];omega
      have b : run i 216<Y :=
        Nat.lt_of_lt_of_le (ClockResidue.blockBound _ _ _ v)
          (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<3) (by omega)))
      simp [E,Core,b,Nat.not_le_of_lt b]
  have a : tally (fun x => x%3≠0) (2^d) ≤ 216*tally MinimalUnit (2^d) + tally E (2^d) := by
    apply Nat.le_trans _ (Nat.add_le_add_right (common Y 216 (2^d)) _)
    unfold tally
    rw [← TripleAverage.add]
    apply HubVariance.mono
    intro i _
    unfold E
    by_cases e : Core Y 216 i <;> by_cases z : i%3≠0 <;> simp [bit,e,z]
  have r : 2*2^d = 2^216*2^(d+1-216) := by
    rw [← Nat.pow_add,Nat.add_sub_of_le (by omega),Nat.pow_succ,Nat.mul_comm]
  have y : Y=3^120*2^(d+1-216) := rfl
  have u := units3 (2^d)
  have v : 2^8≤2^d := Nat.pow_le_pow_right (by decide : 0<2) (by omega)
  omega
#print axioms explicitBound
end PrimitiveRoots
