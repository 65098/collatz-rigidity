import PaperSize
import PaperBridge
namespace PaperExact
open Finset PaperEnergy PaperTriple

def exps (v : ℕ) := (Icc 1 6).filter (fun e => (2^e*v)%9=4 ∨ (2^e*v)%9=7)

theorem exactlyTwo (v : ℕ) (u : v%3≠0) : (exps v).card=2 := by
  have key : exps v = exps (v%9) := by
    unfold exps
    apply filter_congr
    intro e _
    rw [Nat.mul_mod (2^e) v 9,Nat.mul_mod (2^e) (v%9) 9,Nat.mod_mod]
  rw [key]
  have g : ∀ r : Fin 9, r.val%3≠0 → (exps r.val).card=2 := by decide +kernel
  exact g ⟨v%9,by omega⟩ (by dsimp;omega)

theorem parent {v e : ℕ} (o : v%2=1) (h : e ∈ exps v) :
    let x := (2^e*v-1)/3
    0<x ∧ PaperSize.child v x ∧ 3*x < 64*v ∧ 3*x+1=2^e*v := by
  obtain ⟨r,s⟩ := mem_filter.mp h
  obtain ⟨p,q⟩ := mem_Icc.mp r
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show e≠0 by omega)
  change (2^(i+1)*v)%9=4 ∨ (2^(i+1)*v)%9=7 at s
  change i+1≤6 at q
  have d : 2 ∣ 2^(i+1)*v := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
  let x := (2^(i+1)*v-1)/3
  have eq : 3*x+1=2^(i+1)*v := by unfold x;omega
  have odd : x%2=1 := by omega
  have bound := Nat.mul_le_mul_right v (Nat.pow_le_pow_right (by decide : 0<2) q)
  norm_num at bound
  change 0<x ∧ PaperSize.child v x ∧ 3*x<64*v ∧ 3*x+1=2^(i+1)*v
  exact ⟨by omega,⟨odd,by omega,by omega,PaperNonunit.step odd o eq⟩,by omega,eq⟩

theorem arbitraryCover {k : ℕ} {S : Finset ℕ} (p : Pos S) (F : Fin k → ℕ → Prop)
    (h : ∀ i, B3 (F i)) (c : ∀ x ∈ S, ∃ i, F i x) :
    energy3 S ≤ 6*k^3*S.card^3 := by
  by_cases l : 0<k
  · exact cover p l F h c
  have z : S=∅ := by
    apply eq_empty_of_forall_notMem
    intro x m
    obtain ⟨i,_⟩ := c x m
    exact l (Nat.zero_lt_of_lt i.isLt)
  simp [z,energy3,mixed,pairs]
#print axioms exactlyTwo
#print axioms parent
#print axioms arbitraryCover
end PaperExact
namespace PaperExact
theorem distinct {v : ℕ} (o : v%2=1) :
    Set.InjOn (fun e : ℕ => (2^e*v-1)/3) (↑(exps v) : Set ℕ) := by
  intro i p j q eq
  change (2^i*v-1)/3=(2^j*v-1)/3 at eq
  have a := (parent o p).2.2.2
  have b := (parent o q).2.2.2
  have e : 2^i*v=2^j*v := by rw [←a,←b,eq]
  exact (pow_right_strictMono₀ (by decide : (1:ℕ)<2)).injective
    (Nat.eq_of_mul_eq_mul_right (show 0<v by omega) e)
#print axioms distinct
end PaperExact
