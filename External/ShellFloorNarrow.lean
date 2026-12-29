import ShellFloorBand

/-! The clock interval for ready sources in a narrow height range. -/
namespace ShellFloorBand
open Finset CrossScale Clock24 MinOrdinary MinArrival MinDrift MinRadius
open PeriodPropagation ShellInput
variable {H L A : ℕ} {B : Finset ℕ}

theorem interval {U : Finset ℕ} {a b : ℝ} (s : a ≤ b)
    (p : ∀ i ∈ U, a ≤ D*i ∧ D*i ≤ b) : (U.card:ℝ) ≤ 1+(b-a)/D := by
  rcases U.eq_empty_or_nonempty with e|w
  · rw [e,card_empty,Nat.cast_zero]
    exact add_nonneg zero_le_one (div_nonneg (sub_nonneg.mpr s) driftPos.le)
  have g : U ⊆ Icc (U.min' w) (U.max' w) :=
    fun i v => mem_Icc.mpr ⟨min'_le _ i v,le_max' _ i v⟩
  have l := min'_le U _ (max'_mem U w)
  apply (Nat.cast_le.mpr (card_le_card g)).trans
  rw [Nat.card_Icc,Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_one]
  have t : (U.max' w:ℝ) - U.min' w ≤ (b-a)/D := by
    rw [le_div_iff₀ driftPos]
    linarith only [(p _ (min'_mem U w)).1,(p _ (max'_mem U w)).2]
  linarith only [t]

theorem band (l : 64≤L) (u : A≤H)
    (q : ∀ b ∈ B, b%2=1 ∧ 2^A ≤ b ∧ b<2^H ∧ ready b ∧ ∀ i, 2^L ≤ run b i) :
    saved*(∑ b ∈ B, 1/(b:ℝ)) ≤
      (1+(((H:ℝ)-A)*Real.log 2+50000*radius (2^H))/D)*cost L := by
  have a : ∀ b ∈ B, ∃ j, first b j ∧ close b j := by
    intro b hb
    obtain ⟨j,f,_,w,_⟩ := (q b hb).2.2.2.1
    exact ⟨j,f,w⟩
  choose! j f w using a
  apply (clocks (j:=j) l (fun b hb => ⟨(q b hb).1,f b hb,(q b hb).2.2.2.2 _⟩)).trans
  apply mul_le_mul_of_nonneg_right _ (nonneg _)
  let v := radius (2^H)
  have e : ((H:ℝ)-A)*Real.log 2+50000*radius (2^H) =
      (H*Real.log 2+25000*v)-(A*Real.log 2-25000*v) := by unfold v; ring
  rw [e]
  apply interval
  · have r : 0≤v := Real.sqrt_nonneg _
    linarith only [r,mul_le_mul_of_nonneg_right (Nat.cast_le.mpr u)
      (Real.log_nonneg (by norm_num : (1:ℝ)≤2))]
  intro i hi
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hi
  obtain ⟨_,d,t,_⟩ := q b hb
  have p := (Nat.two_pow_pos A).trans_le d
  have r : radius b ≤ v := MinRadius.mono p t.le
  have g := Real.log_le_log (by positivity : (0:ℝ)<2^A)
    (show (2:ℝ)^A≤b by exact_mod_cast d)
  have k := Real.log_le_log (by positivity : (0:ℝ)<b)
    (show (b:ℝ)≤2^H by exact_mod_cast t.le)
  rw [Real.log_pow] at g k
  obtain ⟨i,j'⟩ := abs_le.mp (w b hb).2.1
  exact ⟨by linarith only [g,i,r],by linarith only [k,j',r]⟩

#print axioms band
end ShellFloorBand
