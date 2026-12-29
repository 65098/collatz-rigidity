import Q1HitClock
import Q2ReadyMass
import Q3ShellOdd
import Q3TreeHit
import PeriodPropagation

/-! Push the harmonic mass of ordinary positive sources to odd representatives. -/
namespace PeriodSources
open Finset CrossScale Clock24 PeriodMoment Q1Retention Q2ReadyMass PeriodPropagation Filter
noncomputable section

theorem power (x : ℕ) : ∃ d : ℕ, x=2^d*oddPart x := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    rw [oddPart]
    split
    · next u =>
        obtain ⟨d,e⟩ := ih (x/2) (by omega)
        refine ⟨d+1,?_⟩
        rw [pow_succ',mul_assoc,←e]
        omega
    · exact ⟨0, by simp⟩

theorem fibre (x : ℕ) (A : Finset ℕ) (a : ∀ z ∈ A, oddPart z = x) :
    (∑ z ∈ A, 1/(z:ℝ)) ≤ 2*(1/(x:ℝ)) := by
  choose d h using power
  have e (z) (b : z ∈ A) : z=2^(d z)*x := (h z).trans (by rw [a z b])
  have inj : Set.InjOn d (A : Set ℕ) := by
    intro i p j q k
    exact (e i p).trans (by rw [k,←e j q])
  have b : (∑ j ∈ A.image d, (1/2:ℝ)^j) ≤ 2 := by
    have w := hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (1/2:ℝ)<1)
    apply le_trans (w.summable.sum_le_tsum _ (fun j _ => by positivity))
    rw [w.tsum_eq]
    norm_num
  rw [sum_image inj] at b
  apply le_trans _ (mul_le_mul_of_nonneg_right b (by positivity : 0 ≤ 1/(x:ℝ)))
  rw [sum_mul]
  apply sum_le_sum
  intro z p
  conv => lhs; rw [e z p]
  simp [mul_comm]

theorem oddsOnly (A : Finset ℕ) :
    (∑ z ∈ A, 1/(z:ℝ)) ≤ 2*∑ z ∈ A.image oddPart, 1/(z:ℝ) := by
  rw [← sum_fiberwise_of_maps_to (g:=oddPart) (t:=A.image oddPart)
    (fun _ m => mem_image_of_mem _ m),mul_sum]
  exact sum_le_sum fun x _ => fibre x _ (fun z h => (mem_filter.mp h).2)

theorem feed {x h n : ℕ} (o : x%2=1) (l : Q1HitClock.lag x + 241*h/100 < n) :
    saved * (∑ z ∈ sources x (2^h), 1/(z:ℝ)) ≤ 2*∑ j ∈ range n, v j x := by
  let A := sources x (2^h)
  have r := Q3TreeHit.total x (n-1) (A.image oddPart) o (by
    intro y b
    obtain ⟨z,p,rfl⟩ := mem_image.mp b
    obtain ⟨w,r,u⟩ := memInitial.mp p
    obtain ⟨a,k⟩ := mem_Ico.mp w
    obtain ⟨t,_,e,f,_⟩ := Q1HitClock.initialHit a r k u
    refine ⟨(description _ a).2.1,odds z t,by omega,?_⟩
    rw [← Q3ShellOdd.project,e,od x o])
  rw [show n-1+1=n by omega,neg_div] at r
  have b := mul_le_mul_of_nonneg_left (oddsOnly A) saved_pos.le
  change saved * (∑ z ∈ A, 1/(z:ℝ)) ≤ _
  unfold saved at *
  rw [neg_div] at b ⊢
  linarith only [r,b]

#print axioms oddsOnly
#print axioms feed
end
end PeriodSources
