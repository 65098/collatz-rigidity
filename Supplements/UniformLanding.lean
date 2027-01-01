import RightVacuity
import RightInterior
import IslandPortGateLift
namespace UniformLanding
open ForestGateFamily StripRelayBlock StripRelayClock StripCoupledWide StripNearTest Finset
open FloorVisits CrossScale
def index (n : ℕ) := height n/40000+1
def delay (n : ℕ) := 40000*index n + 1-height n

theorem room {n : ℕ} (a : 2^128≤n) :
    2^48 ≤ index n ∧ 0<delay n ∧ delay n≤40001 ∧ width n+delay n ≤ 4*index n := by
  have g : 2^128≤(n+1)^6 := a.trans ((Nat.le_succ _).trans (Nat.le_self_pow (by decide) _))
  have := tiny a
  unfold delay index height at *
  omega

theorem actual {n x : ℕ} (a : 2^128≤n) (p : 0<x) (l : x<2^(39996*index n)) :
    ∃ z∈shell n, Landing (2^height n) (X (index n) x) z (delay n) ∧
      2^width n ∣ z ∧ ¬Ready n z := by
  obtain ⟨j,b,c,d⟩ := room a
  have w := tiny a
  let y := X (index n) x
  have h : 2^(40000*index n)<y := by
    unfold y X
    exact Nat.lt_add_of_pos_right (Nat.mul_pos (Nat.two_pow_pos _) p)
  have u := (RightWide.shell (j:=index n) (i:=x) (a:=0) (by omega) l (by decide)).2
  rw [Nat.add_zero] at u
  change y<_ at u
  have v : 2^(delay n+width n) ∣ y := by
    unfold y X
    exact dvd_add (Nat.pow_dvd_pow 2 (by omega)) (dvd_trans (Nat.pow_dvd_pow 2 (by omega : delay n+width n≤4*index n)) (dvd_mul_right ..))
  rw [pow_add] at v
  obtain ⟨k,e⟩ := v
  let z := 2^width n*k
  have f : y=2^delay n*z := by rw [e,mul_assoc]
  have eq : delay n + height n = 40000*index n+1 := by unfold delay at *;omega
  rw [f,←eq,pow_add] at u
  have upper := Nat.le_of_mul_le_mul_left u.le (Nat.two_pow_pos _)
  rw [f,show 40000*index n=delay n+(height n-1) by omega,pow_add] at h
  have lower : 2^(height n-1)<z := Nat.lt_of_mul_lt_mul_left h
  have dvd : 2^width n ∣ z := dvd_mul_right ..
  refine ⟨z,mem_Ioc.mpr ⟨lower,upper⟩,?_,dvd,RightVacuity.exclude a le_rfl dvd⟩
  change Landing _ y _ _
  rw [f]
  refine ⟨(IslandPortDigitExclusion.half _ _).1,upper,?_⟩
  intro i t
  have g := (IslandPortDigitExclusion.half (2^(delay n-i)*z) i).1
  rw [←mul_assoc,←pow_add,Nat.add_sub_of_le t.le] at g
  rw [g]
  have q : 2^height n<2*z := by
    have r := Nat.mul_lt_mul_of_pos_left lower (by decide : 0<2)
    rwa [←pow_succ',Nat.sub_add_cancel (by omega)] at r
  exact q.trans_le (Nat.mul_le_mul_right _ ((show 2=2^1 by decide).le.trans (Nat.pow_le_pow_right (by decide) (by omega))))

theorem many {n : ℕ} (a : 2^128≤n) :
    ∃ V ⊆ pool (index n), 2^(8071*index n)<V.card ∧
    ∀ x∈V, ∃ z∈shell n, Landing (2^height n) (X (index n) x) z (delay n) ∧
      2^width n ∣ z ∧ ¬Ready n z := by
  obtain ⟨V,v,l,_⟩ := StripCoupledBeyond.model (room a).1
  refine ⟨V,v,l,fun x h => actual a (RightInterior.positive (room a).1 (v h)) ?_⟩
  exact mem_range.mp (mem_sdiff.mp (v h)).1
#print axioms room
#print axioms actual
#print axioms many
end UniformLanding
