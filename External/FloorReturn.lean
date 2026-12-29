import ShellSharp

/-! Removal of same-shell returns. A single deletion serves all
shortcut-clock bands and all residue classes. -/
namespace FloorReturn
open Finset Q3ShellCount CrossScale Clock24 ShellSharp RecordLong
noncomputable section

def layer (h s : ℕ) := (box h).filter fun b => run b s ∈ box h
def bad (h u : ℕ) := (Icc u h).biUnion (layer h)

theorem mem_bad {h u b : ℕ} :
    b ∈ bad h u ↔ ∃ s, u ≤ s ∧ s ≤ h ∧ b ∈ box h ∧ run b s ∈ box h := by
  simp only [bad,layer,mem_biUnion,mem_Icc,mem_filter,and_assoc]

theorem returning {b h s : ℕ} (l : s ≤ h) (a : b ∈ layer h s) :
    2^s ≤ 2*3^odds b s := by
  obtain ⟨m,t⟩ := mem_filter.mp a
  let z := b % 2^s
  let q := b / 2^s
  have u := DeepFork.shadow z q s
  rw [show z+2^s*q=b from Nat.mod_add_div _ _] at u
  have v : q < 2*2^(h-s) := by
    apply (Nat.div_lt_iff_lt_mul (by positivity : 0<2^s)).mpr
    rw [mul_assoc,←pow_add,Nat.sub_add_cancel l,←pow_succ']
    exact (mem_Ico.mp m).2
  have e := PeriodSite.endpoint (show z < 2^s from Nat.mod_lt _ (by positivity))
  have r : 2^h ≤ 2*3^odds b s*2^(h-s) := by
    apply (mem_Ico.mp t).1.trans
    rw [u.2,u.1]
    nlinarith only [e,Nat.mul_le_mul_left (3^odds z s) (show q+1 ≤ 2*2^(h-s) from v)]
  rw [show h=s+(h-s) from (Nat.add_sub_of_le l).symm,pow_add] at r
  simp only [Nat.add_sub_cancel_left] at r
  exact Nat.le_of_mul_le_mul_right r (by positivity)

theorem slice {h s : ℕ} (l : s ≤ h) :
    ((layer h s).card:ℝ) ≤ 2*2^h*(rate/2)^s := by
  have p := rate_pos
  have u : (∑ b ∈ box h, (wt 17 10 b s:ℝ)) = 2^(h-s)*27^s := by
    exact_mod_cast RecordLong.moment l 17 10
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ)<27^s)
  calc
    _ = ∑ _z ∈ layer h s, (27:ℝ)^s := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ z ∈ layer h s, 2*rate^s*(wt 17 10 z s:ℝ) := by
      apply sum_le_sum
      intro z hz
      have t := ShellSharp.price (returning l hz)
      have d := RecordLong.price (x:=z) (r:=s)
        (by decide : 0<10) (by decide : 10≤17) (le_refl (odds z s))
      push_cast at t d
      exact t.trans (mul_le_mul_of_nonneg_left d (by positivity))
    _ ≤ 2*rate^s*(2^(h-s)*27^s) := by
      rw [←mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun z _ _ => Nat.cast_nonneg _)).trans u.le
    _ = _ := by
      rw [div_pow]
      conv => rhs; rw [show (2:ℝ)^h = 2^(h-s)*2^s by rw [←pow_add,Nat.sub_add_cancel l]]
      field_simp

theorem bound (h u : ℕ) : ((bad h u).card:ℝ) ≤ 100*2^h*(rate/2)^u := by
  have p := rate_pos
  have g := hasSum_geometric_of_lt_one (by positivity : (0:ℝ) ≤ rate/2)
    (by norm_num [rate] : rate/2 < 1)
  have m : (∑ j ∈ range (h+1-u), (rate/2)^j) ≤ 50 := by
    apply le_trans (g.summable.sum_le_tsum _ (fun _ _ => by positivity))
    rw [g.tsum_eq]
    norm_num [rate]
  have t := card_biUnion_le (s:=Icc u h) (t:=layer h)
  have r := Nat.cast_le (α:=ℝ) |>.mpr t
  rw [Nat.cast_sum] at r
  apply r.trans
  apply le_trans (sum_le_sum (fun s hs => slice (mem_Icc.mp hs).2))
  rw [show Icc u h = Ico u (h+1) by ext; simp,sum_Ico_eq_sum_range]
  simp_rw [pow_add,←mul_assoc]
  rw [←mul_sum]
  exact (mul_le_mul_of_nonneg_left m (by positivity)).trans_eq (by ring)

theorem separated {h u s d : ℕ} {A : Finset ℕ} {t : ℕ → ℕ}
    (a : ∀ b ∈ A, b ∈ box h ∧ b ∉ bad h u ∧ s ≤ t b ∧ t b ≤ s+h ∧ t b % u = d) :
    ∀ b ∈ A, ∀ c ∈ A, t b < t c → run c (t c - t b) ≠ b := by
  intro b hb c hc l e
  obtain ⟨x,_,p,_,r⟩ := a b hb
  obtain ⟨y,m,_,q,v⟩ := a c hc
  have k : u ≤ t c - t b := by
    have z : (t c - t b) % u = 0 := by
      have eq : t c ≡ t b [MOD u] := v.trans r.symm
      simpa using (Nat.ModEq.sub_right l.le le_rfl eq :
        t c - t b ≡ t b - t b [MOD u])
    exact Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero z)
  exact m (mem_bad.mpr ⟨_,k,by omega,y,by rwa [e]⟩)

#print axioms slice
#print axioms bound
#print axioms separated
end
end FloorReturn
