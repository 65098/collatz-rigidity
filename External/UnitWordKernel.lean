import UnitWordSmooth

/-! Normalized periodic averages for inverse words. -/
namespace UnitWord
open Finset Classical Competition.WordClock
noncomputable section

def kernel (w : List ℕ) (f : ℕ → ℝ) (y : ℕ) : ℝ :=
  if legal y w then factor w.length w.sum * f (endpoint y w) else 0

def mean (q : ℕ) (f : ℕ → ℝ) := (∑ y ∈ range (3^q), f y) / (3:ℝ)^q

theorem kernel_nil (f : ℕ → ℝ) : kernel [] f = f := by
  funext y
  simp [kernel,legal,valid,endpoint,decode,factor]

theorem kernel_append (w : List ℕ) (a : ℕ) (f : ℕ → ℝ) :
    kernel (w ++ [a]) f = kernel w (kernel [a] f) := by
  funext y
  have l : legal y (w ++ [a]) ↔ legal y w ∧ legal (endpoint y w) [a] := by
    simp only [legal, endpoint, List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.cons_append,valid]
    tauto
  have e : endpoint y (w ++ [a]) = endpoint (endpoint y w) [a] := by
    simp [endpoint,decode]
  unfold kernel
  rw [if_congr l rfl rfl,e]
  by_cases h : legal y w
  · by_cases m : legal (endpoint y w) [a]
    · simp only [h,m,and_self,if_true,List.length_append,List.length_singleton,List.sum_append,
        List.sum_singleton,factor,pow_succ,pow_add]
      ring
    · simp [h,m]
  simp [h]

def project (f : ℕ → ℝ) (t : ℕ) := if t%3=1 then f (t/3) else 0

theorem single {a : ℕ} (p : 0<a) (f : ℕ → ℝ) (y : ℕ) :
    kernel [a] f y = (3/(2:ℝ)^a) * project f (2^a*y) := by
  simp [kernel, legal, valid, p, factor, endpoint, decode, undo, project]
  split
  · next h => rw [show (2^a*y-1)/3=2^a*y/3 by omega]
  simp

theorem project_period {q : ℕ} {f : ℕ → ℝ} (h : Function.Periodic f (3^q)) :
    Function.Periodic (project f) (3^(q+1)) := by
  intro t
  unfold project
  rw [pow_succ',show (t+3*3^q)%3=t%3 by omega,
    show (t+3*3^q)/3=t/3+3^q by omega,h]

theorem one_period {q a : ℕ} {f : ℕ → ℝ} (p : 0<a)
    (h : Function.Periodic f (3^q)) :
    Function.Periodic (kernel [a] f) (3^(q+1)) := by
  intro y
  rw [single p,single p,mul_add]
  have t := (project_period h).nat_mul (2^a)
  rw [Nat.cast_id] at t
  rw [t]

#print axioms one_period
theorem permute (a m : ℕ) (g : ℕ → ℝ) (h : Function.Periodic g (3^m)) :
    (∑ y ∈ range (3^m), g (2^a*y)) = ∑ y ∈ range (3^m), g y := by
  let u := fun y : ℕ => 2^a*y%3^m
  have inj : Set.InjOn u (range (3^m) : Set ℕ) := by
    intro x hx y hy e
    exact (Nat.ModEq.cancel_left_of_coprime
      ((Nat.Coprime.pow m a (show Nat.Coprime 3 2 by decide)) : Nat.gcd (3^m) (2^a)=1)
      (show 2^a*x ≡ 2^a*y [MOD 3^m] from e)).eq_of_lt_of_lt (mem_range.mp hx) (mem_range.mp hy)
  have eq : (range (3^m)).image u = range (3^m) := by
    apply eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨y,_,rfl⟩ := mem_image.mp hx
      exact mem_range.mpr (Nat.mod_lt _ (by positivity))
    rw [card_image_of_injOn inj]
  calc
    _ = ∑ y ∈ range (3^m), g (u y) := sum_congr rfl fun _ _ => (h.map_mod_nat _).symm
    _ = _ := by rw [←sum_image inj,eq]

theorem thin (q : ℕ) (f : ℕ → ℝ) :
    (∑ y ∈ range (3^(q+1)), project f y) = ∑ x ∈ range (3^q), f x := by
  unfold project
  rw [←sum_filter,pow_succ]
  apply sum_nbij (fun y => y/3)
  · intro y h
    have := mem_range.mp (mem_filter.mp h).1
    exact mem_range.mpr (by omega)
  · intro x hx y hy e
    have := (mem_filter.mp hx).2
    have := (mem_filter.mp hy).2
    dsimp only at e
    omega
  · intro x hx
    have := mem_range.mp hx
    exact ⟨3*x+1,mem_filter.mpr ⟨mem_range.mpr (by omega),by omega⟩,by dsimp;omega⟩
  · intros; rfl

theorem one_mean {q a : ℕ} {f : ℕ → ℝ} (p : 0<a)
    (h : Function.Periodic f (3^q)) :
    mean (q+1) (kernel [a] f) = mean q f / (2:ℝ)^a := by
  unfold mean
  simp_rw [single p]
  rw [←mul_sum,permute a _ _ (project_period h),thin,pow_succ]
  ring

#print axioms one_mean
theorem kernel_single {a : ℕ} (p : 0<a) (f : ℕ → ℝ) (y : ℕ) :
    kernel [a] f y = if 2^a*y%3=1 then (3/(2:ℝ)^a) * f ((2^a*y-1)/3) else 0 := by
  simp [kernel,legal,valid,p,factor,endpoint,decode,undo]

theorem kernel_concat (w v : List ℕ) (f : ℕ → ℝ) :
    kernel (w ++ v) f = kernel w (kernel v f) := by
  induction v using List.reverseRecOn generalizing f with
  | nil => simp [kernel_nil]
  | append_singleton v a ih => rw [←List.append_assoc,kernel_append,ih,kernel_append v]

theorem kernel_cons (a : ℕ) (w : List ℕ) (f : ℕ → ℝ) :
    kernel (a::w) f = kernel [a] (kernel w f) := kernel_concat [a] w f

theorem kernel_period {q : ℕ} {w : List ℕ} {f : ℕ → ℝ}
    (p : ∀ a ∈ w, 0<a) (h : Function.Periodic f (3^q)) :
    Function.Periodic (kernel w f) (3^(q+w.length)) := by
  induction w with
  | nil => simpa [kernel_nil]
  | cons a w ih =>
    rw [kernel_cons,List.length_cons,←Nat.add_assoc]
    exact one_period (p a (by simp)) (ih (fun b hb => p b (List.mem_cons_of_mem _ hb)))

theorem kernel_mean {q : ℕ} {w : List ℕ} {f : ℕ → ℝ}
    (p : ∀ a ∈ w, 0<a) (h : Function.Periodic f (3^q)) :
    mean (q+w.length) (kernel w f) = mean q f / (2:ℝ)^w.sum := by
  induction w with
  | nil => simp [kernel_nil]
  | cons a w ih =>
    have t : ∀ b ∈ w, 0<b := fun b hb => p b (List.mem_cons_of_mem _ hb)
    rw [kernel_cons,List.length_cons,←Nat.add_assoc,one_mean (p a (by simp))
      (kernel_period t h),ih t,List.sum_cons,pow_add]
    ring

#print axioms kernel_single
#print axioms kernel_append
#print axioms kernel_period
#print axioms kernel_mean
end
end UnitWord
