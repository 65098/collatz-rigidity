-- Lean 4.30.0-rc2. The two clocks and even the two first landing
-- labels may differ. Count common coarse phase indices by overlapping high digits.
import StripGateBlocks
namespace StripGateRepeat
open StripGateClock StripGatePixel StripGateBlocks Finset Classical
noncomputable section
def agree (h k w y : ℕ) :=
  let x := y%2^(k+1)
  let M := 2^(h-k)
  let R := 2^(h+1-w)
  M*x<y+2*R ∧ y<M*x+2*R
def row (h k w : ℕ) := (range (2^(h+1))).filter (agree h k w)

theorem bounds {x h w b p : ℕ} (s : x∈Good h) (u : valid h b w)
    (a : admits b w h x {p}) :
    x < (p+1)*2^(h+1-w) ∧ p*2^(h+1-w)≤x+2^(h+1-w) := by
  obtain ⟨z,t,f,r⟩ := a
  have g := mem_singleton.mp r
  have m := pin (entry s u f).2.2 (by unfold valid span at u;omega)
  rw [g] at m
  have q := Nat.mod_add_div x (2^(h+1-w))
  have v := Nat.mod_lt x (Nat.two_pow_pos (h+1-w))
  have pos := Nat.two_pow_pos (h+1-w)
  unfold digit at m
  rw [mul_comm (p+1),mul_comm p]
  rcases m with rfl|rfl <;> simp only [mul_add,mul_one] <;> omega

theorem close {y h k w b a p : ℕ} (d : k<h)
    (s : y∈Good h) (s' : y%2^(k+1)∈Good k)
    (u : valid h b w) (u' : valid k a w)
    (v : admits b w h y {p}) (v' : admits a w k (y%2^(k+1)) {p}) :
    agree h k w y := by
  obtain ⟨l,m⟩ := bounds s u v
  obtain ⟨r,t⟩ := bounds s' u' v'
  have z := Nat.mul_lt_mul_of_pos_left r (Nat.two_pow_pos (h-k))
  have f := Nat.mul_le_mul_left (2^(h-k)) t
  have e : h-k+(k+1-w)=h+1-w := by unfold valid span at u';omega
  rw [mul_left_comm,← pow_add,e,add_mul,one_mul] at z
  rw [mul_left_comm,← pow_add,e,mul_add,← pow_add,e] at f
  rw [add_mul,one_mul] at l
  unfold agree
  dsimp only;omega

theorem narrow {h k w y z : ℕ} (d : k<h) (e : w≤k+1)
    (l : y<z) (u : agree h k w y) (v : agree h k w z)
    (s : y/2^(k+1)=z/2^(k+1)) : z-y < 8*2^(k+1-w) := by
  have a := Nat.mod_add_div y (2^(k+1))
  have b := Nat.mod_add_div z (2^(k+1))
  rw [s] at a
  have r : z-y=z%2^(k+1)-y%2^(k+1) := by omega
  let M := 2^(h-k)
  have g : 2≤M := (show 2=2^1 by decide).le.trans
    (Nat.pow_le_pow_right (by decide) (by omega))
  have q : M*(z-y)<z-y+4*2^(h+1-w) := by
    unfold M
    unfold agree at u v
    dsimp only at u v
    conv_lhs => rw [r,Nat.mul_sub]
    omega
  have f := Nat.mul_le_mul_right (z-y) g
  apply Nat.lt_of_mul_lt_mul_left (a:=M)
  rw [mul_left_comm,show M*2^(k+1-w)=2^(h+1-w) by unfold M;rw [← pow_add];congr 1;omega]
  omega

theorem count {h k w : ℕ} (d : k<h) (e : w≤k+1) :
    (row h k w).card * 2^w ≤ 8*2^(h+1) := by
  let M := 8*2^(k+1-w)
  have g : (row h k w).card ≤ 2^(h-k)*M := by
    rw [← card_range (2^(h-k)),← card_range M,← card_product]
    apply card_le_card_of_injOn (fun y => (y/2^(k+1),y%M))
    · intro y v
      refine mem_product.mpr ⟨mem_range.mpr ?_,mem_range.mpr (Nat.mod_lt _ (by unfold M;positivity))⟩
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _),← pow_add,show h-k+(k+1)=h+1 by omega]
      exact mem_range.mp (mem_filter.mp v).1
    have a {y z} (u : y∈row h k w) (v : z∈row h k w)
        (l : y<z) (m : y/2^(k+1)=z/2^(k+1)) (r : y%M=z%M) : False :=
      (narrow d e l (mem_filter.mp u).2 (mem_filter.mp v).2 m).not_ge
        (Nat.le_of_dvd (by omega) ((Nat.modEq_iff_dvd' l.le).mp r))
    intro y u z v r
    rcases lt_trichotomy y z with l|l|l
    · exact (a u v l (congrArg Prod.fst r) (congrArg Prod.snd r)).elim
    · exact l
    exact (a v u l (congrArg Prod.fst r.symm) (congrArg Prod.snd r.symm)).elim
  apply (Nat.mul_le_mul_right _ g).trans
  unfold M
  rw [mul_left_comm,← pow_add,mul_assoc,← pow_add,show h-k+(k+1-w)+w=h+1 by omega]
open Filter GuardSourceTower GateTest
def bad (h : ℕ) := ((range h).filter fun k => h/40≤k+1).biUnion
    fun k => row h k (h/40)
def pool (h : ℕ) := Good h \ bad h

theorem width : ∀ᶠ h in atTop, (h+1)^3≤2^(h/40) := by
  have s := tendsto_pow_const_div_const_pow_of_one_lt 3 (by norm_num : (1:ℝ)<2)
  obtain ⟨n,p⟩ := eventually_atTop.mp (s.eventually
    (gt_mem_nhds (by norm_num : (0:ℝ)<1/(80:ℝ)^3)))
  filter_upwards [eventually_ge_atTop (max (40*n) 1000000)] with h v
  have r := p (h/40) (by omega)
  rw [div_lt_div_iff₀ (by positivity) (by positivity),one_mul] at r
  apply (Nat.pow_le_pow_left (show h+1≤h/40*80 by omega) 3).trans
  rw [mul_pow]
  exact_mod_cast r.le

theorem size (h : ℕ) : (bad h).card*2^(h/40) ≤ h*(8*2^(h+1)) := by
  apply (Nat.mul_le_mul_right _ card_biUnion_le).trans
  rw [sum_mul]
  apply (sum_le_card_nsmul _ _ (8*2^(h+1)) (fun k m => count (mem_range.mp (mem_filter.mp m).1)
    (mem_filter.mp m).2)).trans
  rw [smul_eq_mul]
  exact Nat.mul_le_mul_right _ ((card_le_card (filter_subset _ _)).trans_eq (card_range _))

theorem paid : Summable (mass bad) := by
  have z : Summable (fun h : ℕ => 1/((h:ℝ)+1)^2) := by
    simpa using (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by decide : 1<2))
  apply Summable.of_norm_bounded_eventually (z.mul_left 8)
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [width] with h v
  have p : (bad h).card*(h+1)^2≤8*2^(h+1) := by
    have e := (Nat.mul_le_mul_left (bad h).card v).trans (size h)
    rw [show 3=2+1 by decide,pow_succ,← mul_assoc] at e
    exact Nat.le_of_mul_le_mul_right (e.trans (by rw [mul_comm h];exact Nat.mul_le_mul_left _ (Nat.le_succ h))) (Nat.succ_pos _)
  unfold mass
  rw [Real.norm_of_nonneg (by positivity),← mul_div_assoc,mul_one,
    div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast p

theorem criterion : (∀ x, 0<x → Converges x) ↔ Summable (scaled pool) := by
  rw [StripGateClock.criterion]
  constructor
  · intro a
    apply Summable.of_nonneg_of_le (fun _ => by unfold scaled;positivity) _ a
    intro h
    exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (Nat.cast_le.mpr
      (card_le_card sdiff_subset)) (by positivity)) (by positivity)
  intro a
  apply Summable.of_nonneg_of_le (fun _ => by unfold scaled;positivity) _ (a.add (paid.mul_left 8))
  intro h
  have q : Good h ⊆ pool h ∪ bad h := by
    intro x m
    by_cases g : x∈bad h
    · exact mem_union_right _ g
    exact mem_union_left _ (mem_sdiff.mpr ⟨m,g⟩)
  have c : ((Good h).card:ℝ) ≤ (pool h).card+((bad h).card:ℝ) := by
    exact_mod_cast (card_le_card q).trans (card_union_le _ _)
  have t : scaled bad h≤8*mass bad h :=
    (cost bad h).trans_eq (by unfold mass;rw [pow_succ];field_simp;ring)
  apply le_trans _ (add_le_add le_rfl t)
  unfold scaled
  rw [← add_div,← add_div]
  exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right c (by positivity)) (by positivity)
theorem distinct {y h k w b a p : ℕ} (d : k<h)
    (s : y∈Good h) (s' : y%2^(k+1)∈Good k) (n : y∉bad h)
    (u : valid h b w) (u' : valid k a w) (e : h/40≤w)
    (v : admits b w h y {p}) (v' : admits a w k (y%2^(k+1)) {p}) : False := by
  have g := close d s s' u u' v v'
  have f := (mem_filter.mp (mem_filter.mp (mem_filter.mp s).1).1).1
  rw [← pow_succ'] at f
  apply n
  refine mem_biUnion.mpr ⟨k,mem_filter.mpr ⟨mem_range.mpr d,by unfold valid span at u';omega⟩,
    mem_filter.mpr ⟨f,?_⟩⟩
  have r := Nat.pow_le_pow_right (by decide : 0<2) (show h+1-w≤h+1-h/40 by omega)
  unfold agree at *
  dsimp only at g ⊢
  omega

#print axioms count
#print axioms paid
#print axioms criterion
#print axioms distinct
end
end StripGateRepeat
