import FloorDeadline

/-! Charge low peaks to the occupied color, and high peaks only to the long tail. -/
namespace FloorColor
open Finset Clock24 CrossScale ChargeLanding Q3ShellCount Classical UnitWord
noncomputable section
variable {b h k u z : ℕ} {P : ℕ → Prop} {A Z : Finset ℕ}

def mass (P : ℕ → Prop) (k u : ℕ) : ℝ :=
  ∑ z ∈ (Ico (2^(k-1)) (2^(k+u))).filter P, (1:ℝ)/z

def cost (u : ℕ) (M : ℝ) :=
  100*(ShellSharp.rate/2)^u + 32*RecordAntichain.C*u*(M+1000*(999/1000:ℝ)^u)

def admissible (P : ℕ → Prop) (k z : ℕ) : Prop :=
  2^(k-1) ≤ z ∧ P z ∧ FloorRestart.rapid z (z.log2-k)

theorem stop (a : 3≤k) (m : 2^k ≤ b) (h : ℕ) :
    ∃ s ≤ 10*h, (∀ i ≤ s, 2^(k-1) ≤ run b i) ∧ (run b s < 2^k ∨ s=10*h) := by
  have v := Nat.pow_le_pow_right (by decide : 0<2) (show k-1≤k by omega)
  by_cases q : ∃ i, i≤10*h ∧ run b i < 2^k
  · obtain ⟨l,r⟩ := Nat.find_spec q
    refine ⟨Nat.find q,l,?_,.inl r⟩
    intro i hi
    cases i with
    | zero => exact v.trans m
    | succ i =>
      have g : 2^k ≤ run b i :=
        le_of_not_gt (fun lt => Nat.find_min q (by omega : i<Nat.find q) ⟨by omega,lt⟩)
      have f : run b i ≤ 2*run b (i+1) := by
        rw [shifted]
        change run b i ≤ 2*T (run b i)
        unfold T
        split <;> omega
      rw [show 2^k = 2*2^(k-1) by rw [←pow_succ',show k-1+1=k by omega]] at g
      omega
  exact ⟨10*h, le_rfl, fun i hi => v.trans (le_of_not_gt fun r => q ⟨i,hi,r⟩),.inr rfl⟩

theorem small (a : 3≤k) (m : admissible P k z) : 4≤z :=
  (Nat.pow_le_pow_right (by decide : 0<2) (by omega : 2 ≤ k-1)).trans m.1

theorem cut (a : 3≤k) (m : 2^k ≤ b) (n : b<2^(h+1)) (o : b%2=1)
    (q : ∀ t≤10*h, P (run b t)) :
    ∃ t ≤ 8*h, FloorWord.peak b t ∧ admissible P k (run b t) := by
  obtain ⟨s,j,f,g⟩ := stop a m h
  obtain ⟨t,v,p,r⟩ := FloorRestart.peak b s
  have w := f t v
  have c := FloorWord.clock ((Nat.pow_le_pow_right (by decide : 0<2)
    (by omega : 2≤k-1)).trans w) o rfl p (by rwa [←pow_succ'])
  refine ⟨t,c,p,w,q t (v.trans j),fun i hi => r i ?_⟩
  have ne := ((Nat.two_pow_pos _).trans_le w).ne'
  rcases g with e|e
  · by_cases d : k≤(run b t).log2
    · have u := Nat.log2_self_le ne
      rw [←Nat.add_sub_of_le d] at u
      have y := FloorFar.duration (k:=k) (r:=s-t) u (by rwa [←shifted,Nat.add_sub_of_le v])
      omega
    omega
  have u : run b t < 2^(h+2) := by
    have y := FloorDeadline.upper o p
    have z : 2 ≤ 2^(h+1) := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 1≤h+1)
    rw [show h+2=h+1+1 by omega,pow_succ]
    omega
  have := (Nat.log2_lt ne).mpr u
  omega

theorem far (q : ∀ z ∈ Z, 2^(k+u) ≤ z ∧ FloorRestart.rapid z (z.log2-k)) :
    (∑ z ∈ Z, (1:ℝ)/z) ≤ 1000*(999/1000:ℝ)^u := by
  let f := fun z : ℕ => z.log2-k
  have t (z) (hz : z ∈ Z) : u ≤ f z ∧ z ∈ box (k+f z) := by
    have a := (q z hz).1
    have p := ((Nat.two_pow_pos _).trans_le a).ne'
    have b := (Nat.le_log2 p).mpr a
    unfold f
    rw [Nat.add_sub_of_le (show k≤z.log2 by omega)]
    exact ⟨by omega,mem_Ico.mpr ⟨Nat.log2_self_le p,Nat.lt_log2_self⟩⟩
  have g := RecordDyadic.geometric (K:=u) (I:=Z.image f)
    (by norm_num : (0:ℝ) ≤ 999/1000) (by norm_num) (by
      intro d hd
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hd
      exact (t z hz).1)
  apply le_trans _ (g.trans_eq (by norm_num;ring))
  rw [←sum_fiberwise_of_maps_to (g:=f) (t:=Z.image f) (fun z hz => mem_image_of_mem _ hz)]
  apply sum_le_sum
  intro d _
  let B := Z.filter fun z => f z=d
  have w : B ⊆ box (k+d) := by
    intro z hz
    rw [←(mem_filter.mp hz).2]
    exact (t z (mem_filter.mp hz).1).2
  have b := RecordShell.long (h:=d) (by omega : d≤k+d) w (by
    intro z hz
    exact (q z (mem_filter.mp hz).1).2 d (mem_filter.mp hz).2.ge)
  apply le_trans (b:=∑ _z ∈ B, (1:ℝ)/2^(k+d))
  · exact sum_le_sum fun z hz => one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast (mem_Ico.mp (w hz)).1)
  rw [sum_const,nsmul_eq_mul,←mul_div_assoc,mul_one,div_le_iff₀ (by positivity),mul_comm]
  exact b

theorem sum (q : ∀ z ∈ Z, admissible P k z) (u : ℕ) :
    (∑ z ∈ Z, (1:ℝ)/z) ≤ mass P k u + 1000*(999/1000:ℝ)^u := by
  rw [←sum_filter_add_sum_filter_not Z (fun z => z < 2^(k+u))]
  apply add_le_add
  · apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
    intro z hz
    obtain ⟨a,b⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨(q z a).1,b⟩,(q z a).2.1⟩
  · exact far fun z hz => ⟨le_of_not_gt (mem_filter.mp hz).2,(q z (mem_filter.mp hz).1).2.2⟩

theorem bound (a : 3≤k) (l : k≤h) (r : 0<u)
    (q : ∀ b ∈ A, b ∈ box h ∧ b%2=1 ∧ b%3≠0 ∧ ∀ t≤10*h, P (run b t)) :
    (A.card : ℝ) ≤ cost u (mass P k u) * 2^h := by
  have pick (b) (hb : b ∈ A) := cut a
    ((Nat.pow_le_pow_right (by decide : 0<2) l).trans (mem_Ico.mp (q b hb).1).1)
    (mem_Ico.mp (q b hb).1).2 (q b hb).2.1 (q b hb).2.2.2
  choose! t v using pick
  let f := fun b => run b (t b)
  let E := A.image f
  have g (z) (hz : z ∈ E) : admissible P k z := by
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hz
    exact (v b hb).2.2
  have e := FloorReturn.total (A:=A) (t:=t) (h:=h) (Z:=E) r
    (fun z hz => small a (g z hz)) (fun b hb =>
      ⟨(q b hb).1,(q b hb).2.1,(q b hb).2.2.1,mem_image_of_mem f hb,(v b hb).2.1⟩)
  have pc := RecordAntichain.C_pos
  exact e.trans (mul_le_mul_of_nonneg_right
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (sum g u) (by positivity))) (by positivity))

#print axioms cut
#print axioms far
#print axioms bound
end
end FloorColor
