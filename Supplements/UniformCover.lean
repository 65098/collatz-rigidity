import UniformRate
import IslandPortFull
namespace UniformCover
open IslandPortTower IslandPortCharge IslandLadderLog UniformBarrier
open Finset Filter
noncomputable section

def raw {h : ℕ} (c : Cover h) :=
  (6*(step h:ℝ)+2)*(6*h+1:ℝ)*mass c * 2^(depth h+step h)/2^h

theorem ident {h : ℕ} (c : Cover h) : cost c = raw c * frac (root h ^ 2) := by
  have b : root h^2 ≤ depth h+step h := Nat.sqrt_le' _
  unfold cost raw frac budget
  push_cast
  have t : (2:ℝ)^(depth h+step h) =
      2^(depth h+step h-root h^2)*2^(root h^2) := by
    rw [←pow_add,Nat.sub_add_cancel b]
  rw [t]
  field_simp

theorem series (c : ∀ h, Cover h) :
    Summable (fun h => cost (c h)) ↔
    Summable (fun h => raw (c h)/((root h:ℝ)+1)) := by
  have p (n : ℕ) : 0≤raw (c n) := by
    have y : 0≤mass (c n) := add_nonneg (sum_nonneg (fun i _ => (c n).pos i))
      (sum_nonneg (fun i _ => (c n).nonneg i))
    unfold raw
    positivity
  simp_rw [ident]
  have a := exactRate (fun n => root n^2) (fun n => raw (c n)) p
  simpa only [scaleAt,pow_two,Nat.sqrt_eq] using a

theorem adjusted {h : ℕ} (a : Ready h) (c : Cover h) :
    raw c = (6*(step h:ℝ)+2)*(6*h+1:ℝ)*mass c/2^(7*step h) := by
  have e : h = depth h+step h+7*step h := by unfold depth;have := a.1;omega
  have f : (2:ℝ)^h=2^(depth h+step h)*2^(7*step h) := by rw [←pow_add,←e]
  unfold raw
  rw [f]
  field_simp

theorem fullLower : ∃ D : ℝ, 1≤D ∧ ∀ h (a : Ready h),
    4*(6*(step h:ℝ)+2)*(6*h+1:ℝ) ≤
    D*((root h:ℝ)+1)*cost (IslandPortFull.full h a) := by
  obtain ⟨D,p,w⟩ := rateBounds
  refine ⟨D,p,fun h a => ?_⟩
  have m : mass (IslandPortFull.full h a)=(2:ℝ)^(7*step h+2) := by
    change (∑ _ ∈ range (2^(7*step h+2)), (1:ℝ))+(∑ _ ∈ (∅ : Finset ℕ), (0:ℝ))=_
    rw [sum_empty,add_zero,sum_const,card_range,nsmul_eq_mul,mul_one,Nat.cast_pow,Nat.cast_ofNat]
  rw [ident,adjusted a,m,pow_add]
  have u := (w (root h^2)).1
  simp only [scaleAt,pow_two,Nat.sqrt_eq] at u
  rw [pow_two (root h)]
  generalize ex : (2:ℝ)^(7*step h) = X
  have pos : 0<X := by rw [←ex]; positivity
  field_simp
  linarith only [u]
#print axioms ident
#print axioms series
#print axioms adjusted
#print axioms fullLower
end
end UniformCover
