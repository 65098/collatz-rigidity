-- Lean 4.30.0-rc2. The split need not be at the selected source.
import StripLandingWindow
namespace StripLandingRun
open StripLandingCell StripLandingWindow CrossScale Clock24 InverseExit
open SummitResidue PrimitiveRoots Finset Classical
noncomputable section
theorem translated (d : ℕ) {j w z q i h : ℕ} {S : Finset ℕ} (e : h+w≤j+1)
    (p : ∀ x∈S, node j w z q i x ∧ Bad h ((x+d)%2^h)) :
    S.card ≤ 2^(j+1-w-h)*tally (Bad h) (2^h) := by
  let D := j+1-w
  let Y := (range (2^D)).filter (fun x => Bad h (x%2^h))
  have u : S.card≤Y.card := by
    apply card_le_card_of_injOn (fun x => (x+d)%2^D)
    · intro x v
      refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (Nat.two_pow_pos _)),?_⟩
      rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by unfold D;omega : h≤D))]
      exact (p _ v).2
    have b {x y} (a : x∈S) (c : y∈S) (g : x%2^D=y%2^D) (l : x<y) : False := by
      have r : 2^D≤y-x := Nat.le_of_dvd (by omega) ((Nat.modEq_iff_dvd' l.le).mp g)
      exact (close (p x a).1 (p y c).1 (by omega)).not_ge r
    intro x a y c g0
    have g : x%2^D=y%2^D := Nat.ModEq.add_right_cancel' d g0
    rcases lt_trichotomy x y with l|l|l
    · exact (b a c g l).elim
    · exact l
    exact (b c a g.symm l).elim
  have f := AdjacentSmall.repeatCount (Bad h) (2^h) (Nat.two_pow_pos _) (2^(D-h))
  rw [← pow_add,Nat.sub_add_cancel (by unfold D;omega : h≤D)] at f
  apply u.trans
  rw [← f]
  exact_mod_cast (StripLaw.count (fun x => Bad h (x%2^h)) (2^D)).symm.le

theorem each (d : ℕ) {w L j h : ℕ} (l : floor w≤L) (p : 1≤w) (A K : ℕ)
    (e : h+w≤j+1) (S Z : Finset ℕ)
    (u : ∀ x∈S, 2^j≤x ∧ x<2^(j+1) ∧ Bad h ((x+d)%2^h) ∧ ∃ z∈Z, fixed L A K z x) :
    S.card ≤ Z.card*(2*(2^(j+1-w-h)*tally (Bad h) (2^h))) := by
  have s : S ⊆ Z.biUnion (fun z => S.filter (fixed L A K z)) := by
    intro x b
    obtain ⟨z,a,g⟩ := (u x b).2.2.2
    exact mem_biUnion.mpr ⟨z,a,mem_filter.mpr ⟨b,g⟩⟩
  apply (card_le_card s).trans
  apply card_biUnion_le.trans
  apply (sum_le_card_nsmul _ _ (2*(2^(j+1-w-h)*tally (Bad h) (2^h))) (fun z _ => ?_)).trans
  · rw [smul_eq_mul]
  obtain ⟨q,g⟩ := two (j:=j) l p A K z
  let V : Finset ℕ := {1,2}
  let R := fun a => S.filter (node j w z q (slot j z q a))
  have v : S.filter (fixed L A K z) ⊆ V.biUnion R := by
    intro x b
    obtain ⟨m,o⟩ := mem_filter.mp b
    obtain ⟨a,d,t⟩ := g x (u x m).1 (u x m).2.1 o
    exact mem_biUnion.mpr ⟨a,d,mem_filter.mpr ⟨m,t⟩⟩
  apply (card_le_card v).trans
  apply card_biUnion_le.trans
  apply (sum_le_card_nsmul _ _ (2^(j+1-w-h)*tally (Bad h) (2^h)) (fun a _ => ?_)).trans
  · rw [smul_eq_mul,show V.card=2 by decide]
  exact translated d (i:=slot j z q a) (z:=z) (q:=q) e (fun x m =>
    ⟨(mem_filter.mp m).2,(u x (mem_filter.mp m).1).2.2.1⟩)

theorem shell {w L j H : ℕ} (D : ℕ) (l : StripLandingCell.floor w≤L) (p : 1≤w)
    (e : H^2+w≤j+1)
    {A K : ℕ} {S Z : Finset ℕ} (s : shared L A K S Z)
    (f : ∀ x∈S, 2^j≤x ∧ x<2^(j+1) ∧ (∃ d<D, Bad (H^2) ((x+d)%2^(H^2)))) :
    (2:ℝ)^w*(∑ x∈S, (x:ℝ)⁻¹) ≤
      4*D*Z.card*((tally (Bad (H^2)) (2^(H^2)):ℝ)/2^(H^2)) := by
  let U := fun d => S.filter fun x => Bad (H^2) ((x+d)%2^(H^2))
  have g : S ⊆ (range D).biUnion U := by
    intro x a
    obtain ⟨d,b,v⟩ := (f x a).2.2
    exact mem_biUnion.mpr ⟨d,mem_range.mpr b,mem_filter.mpr ⟨a,v⟩⟩
  have b : S.card≤D*(Z.card*(2*(2^(j+1-w-H^2)*tally (Bad (H^2)) (2^(H^2))))) := by
    apply (card_le_card g).trans
    apply card_biUnion_le.trans
    apply (sum_le_card_nsmul _ _ (Z.card*(2*(2^(j+1-w-H^2)*tally (Bad (H^2)) (2^(H^2)))))
      (fun d _ => each d l p A K e (U d) Z (fun x v => ?_))).trans
    · rw [card_range,smul_eq_mul]
    obtain ⟨r,t⟩ := mem_filter.mp v
    exact ⟨(f x r).1,(f x r).2.1,t,s x r⟩
  have m : (S.card:ℝ)≤(D:ℝ)*((Z.card:ℝ)*(2*(2^(j+1-w-H^2)*(tally (Bad (H^2)) (2^(H^2)):ℝ)))) := by
    exact_mod_cast b
  have t : (2:ℝ)^(j+1-w-H^2)*2^w*2^(H^2)=2^j*2 := by
    rw [← pow_add,← pow_add,show j+1-w-H^2+w+H^2=j+1 by omega,pow_succ]
  apply (mul_le_mul_of_nonneg_left
    (sum_le_card_nsmul _ _ ((2:ℝ)^j)⁻¹ (fun x a => ?_)) (by positivity : 0≤(2:ℝ)^w)).trans
  · rw [nsmul_eq_mul]
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right m (by positivity))
      (by positivity : 0≤(2:ℝ)^w)).trans
    apply le_of_eq
    rw [← div_eq_mul_inv,← mul_div_assoc,← mul_div_assoc]
    rw [div_eq_div_iff (by positivity) (by positivity)]
    linear_combination 2*(D:ℝ)*(Z.card:ℝ)*(tally (Bad (H^2)) (2^(H^2)):ℝ)*t
  rw [← one_div,← one_div]
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (f x a).1)


def together (x h D : ℕ) := ∀ d≤D,
  run (x+d) h=run x h ∧ odds (x+d) h=odds x h

theorem broken {x h D : ℕ} (u : ¬together x h D) :
    ∃ d<D, Bad h ((x+d)%2^h) := by
  by_contra! a
  apply u
  intro d m
  induction d with
  | zero => simp
  | succ d ih =>
    obtain ⟨b,c⟩ := (AdjacentLagExact.balancedMod (x+d) h).mpr (a d m)
    obtain ⟨e,f⟩ := ih (by omega)
    rw [← Nat.add_assoc]
    exact ⟨b.symm.trans e,c.symm.trans f⟩

theorem bound : ∃ C : ℝ, 0≤C ∧ ∀ {w L H D A K : ℕ} {S Z : ℕ → Finset ℕ},
    StripLandingCell.floor w≤L → 1≤w → 1≤H → ∀ J : Finset ℕ,
    (∀ j∈J, H^2+w≤j+1 ∧ shared L A K (S j) (Z j) ∧
      ∀ x∈S j, 2^j≤x ∧ x<2^(j+1) ∧ ¬together x (H^2) D) →
    (H:ℝ)*2^w*(∑ j∈J, ∑ x∈S j, (x:ℝ)⁻¹) ≤ C*D*∑ j∈J, ((Z j).card:ℝ) := by
  obtain ⟨C,c,g⟩ := ActiveWalk.allBad
  refine ⟨4*C,by positivity,?_⟩
  intro w L H D A K S Z l p a J v
  rw [mul_sum,mul_sum]
  apply sum_le_sum
  intro j d
  obtain ⟨e,b,u⟩ := v j d
  have z := shell D l p e b (fun x t => ⟨(u x t).1,(u x t).2.1,broken (u x t).2.2⟩)
  rw [mul_assoc]
  apply (mul_le_mul_of_nonneg_left z (by positivity : 0≤(H:ℝ))).trans
  have t := mul_le_mul_of_nonneg_left (g H a) (by positivity : 0≤4*(D:ℝ)*((Z j).card:ℝ))
  linarith only [t]

theorem repeated {x h D L A K a : ℕ} (b : 2^h*L<x) (u : together x h D)
    (p : Bill L A K x a) (d : ℕ) (v : d≤D) : Bill L A K (x+d) a := by
  rw [InversePrefix.cut b] at p
  rwa [InversePrefix.cut (show 2^h*L<x+d by omega),(u d v).1,(u d v).2]

theorem sameLanding {x h D L z i : ℕ} (b : 2^h*L<x) (u : together x h D)
    (p : FloorVisits.Landing L x z i) (d : ℕ) (v : d≤D) :
    FloorVisits.Landing L (x+d) z i ∧ odds (x+d) i=odds x i := by
  have l : h ≤ i := by
    by_contra! g
    have e := InversePrefix.high b g.le
    rw [p.1] at e
    exact e.not_ge p.2.1
  have shift (t) (a : h≤t) : run (x+d) t = run x t := by
    rw [← Nat.add_sub_of_le a,shifted,(u d v).1,← shifted]
  refine ⟨⟨(shift _ l).trans p.1,p.2.1,fun t m => ?_⟩,?_⟩
  · by_cases g : h≤t
    · rw [shift t g];exact p.2.2 t m
    exact InversePrefix.high (show 2^h*L<x+d by omega) (le_of_not_ge g)
  rw [← Nat.add_sub_of_le l,ChargeLanding.splitOdds,ChargeLanding.splitOdds x,
    (u d v).1,(u d v).2]

#print axioms sameLanding
#print axioms translated
#print axioms shell
#print axioms bound
#print axioms repeated
end
end StripLandingRun
