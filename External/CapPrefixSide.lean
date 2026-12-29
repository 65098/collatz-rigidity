import CapPrefixCylinder
import RecordSplit

/-! Two bounded exponents to avoid a prescribed parent and enter the cylinder. -/
namespace CapPrefix
open Finset UnitWord UnitTail UnitBudgetWords CrossScale CapSix
open StreamEdge (rho)
noncomputable section

def front (e d : ℕ) (A : Finset (List ℕ)) :=
  (A.image (List.cons d)).image (List.cons e)

def coeff (m : ℕ) := (3/64:ℝ)*(3/(2:ℝ)^(2*3^m))

theorem coeff_pos (m : ℕ) : 0 < coeff m := by unfold coeff; positivity

theorem prepend {e x y : ℕ} (p : 1≤e) (g : 2^e*y=3*x+1)
    (A : Finset (List ℕ)) :
    op (A.image (List.cons e)) (rho 0) y = 3/(2:ℝ)^e * op A (rho 0) x := by
  rw [op,sum_image (by intro v _ w _ h; exact (List.cons.inj h).2),op,mul_sum]
  apply sum_congr rfl
  intro w _
  rw [kernel_cons,kernel_single p,g,if_pos (by omega),show (3*x+1-1)/3=x by omega]

theorem sub {e V n : ℕ} {A : Finset (List ℕ)} (p : 1 ≤ e) (l : e ≤ V)
    (s : A ⊆ cube n V) : A.image (List.cons e) ⊆ cube (n+1) V :=
  fun _ hw => CapCylinder.branch_sub p l (image_mono (List.cons e) s hw)

theorem lift {y : ℕ} (o : y%2=1) (u : ¬3∣y) (x m a : ℕ) :
    ∃ e d z : ℕ, valid y e ∧ root y e ≠ x ∧ 1 ≤ d ∧ d ≤ 2*3^m ∧
      z ≡ a [MOD 3^m] ∧ 2^d*root y e=3*z+1 := by
  obtain ⟨e,h,r⟩ := avoid o u x
  have t := h.2.2.2.2.1
  obtain ⟨z,i,b,c,k,g⟩ := UnitCylinder.lift m a (root y e) (by omega)
  refine ⟨e,i+1,z,h,r,by omega,k,c,?_⟩
  rw [pow_succ',mul_assoc,←g]
  unfold T
  split <;> omega

theorem transfer {y e d z m : ℕ} (h : valid y e) (l : 1 ≤ d) (b : d ≤ 2*3^m)
    (g : 2^d*root y e=3*z+1) (A : Finset (List ℕ)) :
    coeff m * op A (rho 0) z ≤ op (front e d A) (rho 0) y := by
  obtain ⟨p,q,_,_,_,_,t,_⟩ := h
  rw [front,prepend p t,prepend l g,←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sum_nonneg (fun w _ => UnitBudgetCut.positive 0 z w))
  have a : (2:ℝ)^e ≤ 64 := (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) q).trans (by norm_num)
  exact mul_le_mul (div_le_div_of_nonneg_left (by norm_num) (by positivity) a)
    (div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_pow_right₀ (by norm_num) b)) (by positivity) (by positivity)

theorem pull {y e d z : ℕ} (g : 2^d*root y e=3*z+1)
    {A : Finset (List ℕ)} {w : List ℕ} (hw : w ∈ front e d A) :
    ∃ v ∈ A, w = e::d::v ∧ endpoint y w = endpoint z v := by
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hw
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
  refine ⟨v,hv,rfl,?_⟩
  have t : endpoint y [e,d] = z := by
    change (2^d*root y e - 1)/3=z
    rw [g]
    omega
  exact (RecordSplit.endpoint_append y [e,d] v).trans (by rw [t])

#print axioms lift
#print axioms transfer
#print axioms pull
end
end CapPrefix

