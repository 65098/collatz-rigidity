-- Lean 4.30.0-rc2. No menu, no distribution assumption. A shared prefix
-- and an affine loss estimate force an absolute polynomial odd low point.
import StripLiftCount
namespace StripLowOdd
open CrossScale Clock24 OddCharge GuardSourceTower Classical
noncomputable section
def high (R m y : ℕ) := ∀ i<m, run y i%2=1 → R≤3*run y i+1

theorem spread {R m y z : ℕ} (p : high R m y)
    (v : run y m=run z m) (o : odds y m=odds z m) :
    R*(z-y) ≤ m*z := by
  have h := upper y m R (fun _ => 1) (by simpa [high] using p)
  have b (n) : bill (fun _ => 1) n=n := by induction n <;> simp_all only [bill]
  rw [b] at h
  have e : loss y m + base y m = top y m := Nat.sub_add_cancel (ordered _ _)
  have g : 3^odds y m*z≤top y m := by
    unfold top;rw [v,o];exact ordered _ _
  by_cases r : R≤m
  · exact Nat.mul_le_mul r (Nat.sub_le _ _)
  have j : (R-m)*top y m ≤ R*base y m := by
    rw [Nat.sub_mul,← e,mul_add R]
    rw [← e] at h
    omega
  have u := (Nat.mul_le_mul_left (R-m) g).trans j
  unfold base at u
  rw [mul_left_comm,mul_left_comm R] at u
  have t := Nat.le_of_mul_le_mul_left u (by positivity : 0<3^odds y m)
  rw [Nat.sub_mul] at t
  rw [Nat.mul_sub];omega

def event (n k m t y : ℕ) := run y m = run (y%2^(k+1)) t ∧ high (2^(8*n)) m y
def bucket (j n k m t : ℕ) := (Finset.range (2^(j+1))).filter (event n k m t)
def strip (j n : ℕ) := j+1-7*n

theorem one {j n k m : ℕ} (t : ℕ) (e : k+7*n≤j) (a : m<2^n) :
    (bucket j n k m t).card ≤ 2^n * 2^(strip j n) := by
  let D := strip j n
  have d : k+1≤D := by unfold D strip;omega
  have sep {y z} (u : y∈bucket j n k m t) (v : z∈bucket j n k m t)
      (l : y<z) (o : odds y m=odds z m) (r : y%2^D=z%2^D) : False := by
    obtain ⟨_,h,g⟩ := Finset.mem_filter.mp u
    obtain ⟨b,f,_⟩ := Finset.mem_filter.mp v
    have i : y%2^(k+1)=z%2^(k+1) := by
      rw [← Nat.mod_mod_of_dvd y (Nat.pow_dvd_pow 2 d),r,Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 d)]
    rw [i] at h
    have u0 := spread g (h.trans f.symm) o
    have w : 2^D≤z-y := Nat.le_of_dvd (by omega) ((Nat.modEq_iff_dvd' l.le).mp r)
    have q := (Nat.mul_le_mul_left (2^(8*n)) w).trans u0
    rw [← pow_add,show 8*n+D=n+(j+1) by unfold D strip;omega,pow_add] at q
    exact (Nat.mul_lt_mul_of_le_of_lt a.le (Finset.mem_range.mp b) (Nat.two_pow_pos n)).not_ge q
  change _ ≤ 2^n*2^D
  rw [← Finset.card_range (2^n),← Finset.card_range (2^D),← Finset.card_product]
  apply Finset.card_le_card_of_injOn (fun y => (odds y m,y%2^D))
  · intro y _
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr ((StripLiftRisk.oddLe _ _).trans_lt a),
      Finset.mem_range.mpr (Nat.mod_lt _ (Nat.two_pow_pos _))⟩
  intro y h z g u
  have o : odds y m=odds z m := congrArg Prod.fst u
  have r : y%2^D=z%2^D := congrArg Prod.snd u
  rcases lt_trichotomy y z with l|l|l
  · exact (sep h g l o r).elim
  · exact l
  exact (sep g h l o.symm r.symm).elim

def block (j n k : ℕ) := (Finset.range (2^n)).biUnion fun m =>
  (Finset.range (2^n)).biUnion fun t => bucket j n k m t
theorem count {j n k : ℕ} (e : k+7*n≤j) :
    (block j n k).card * (2^n)^4 ≤ 2^(j+1) := by
  have l : (block j n k).card≤2^n*(2^n*(2^n*2^(strip j n))) := by
    apply Finset.card_biUnion_le.trans
    apply (Finset.sum_le_card_nsmul _ _ (2^n*(2^n*2^(strip j n))) (fun m a => ?_)).trans
    · rw [Finset.card_range,smul_eq_mul]
    apply Finset.card_biUnion_le.trans
    exact (Finset.sum_le_card_nsmul _ _ _ (fun t _ => one t e (Finset.mem_range.mp a))).trans_eq
      (by rw [Finset.card_range,smul_eq_mul])
  apply (Nat.mul_le_mul_right _ l).trans
  rw [← pow_mul,← pow_add,← pow_add,← pow_add,← pow_add,show
    n+(n+(n+strip j n))+n*4=j+1 by unfold strip;omega]
def casesAt (j : ℕ) := ((Finset.range (j+1)) ×ˢ Finset.range (j+1)).filter
  fun p => j+1≤2^p.1 ∧ p.2+7*p.1≤j
def bad (j : ℕ) := (casesAt j).biUnion fun p => block j p.1 p.2

theorem cap (j : ℕ) : (bad j).card * (j+1)^2 ≤ 2^(j+1) := by
  have a : (casesAt j).card ≤ (j+1)^2 := by
    apply (Finset.card_le_card (Finset.filter_subset _ _)).trans
    rw [Finset.card_product,Finset.card_range,pow_two]
  have b : (bad j).card*(j+1)^4≤(j+1)^2*2^(j+1) := by
    apply (Nat.mul_le_mul_right _ Finset.card_biUnion_le).trans
    rw [Finset.sum_mul]
    apply (Finset.sum_le_card_nsmul _ _ (2^(j+1)) (fun p t => ?_)).trans
    · rw [smul_eq_mul];exact Nat.mul_le_mul_right _ a
    obtain ⟨_,l,v⟩ := Finset.mem_filter.mp t
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left l 4)).trans (count v)
  rw [show 4=2+2 by decide,pow_add,← mul_assoc,mul_comm ((j+1)^2) (2^(j+1))] at b
  exact Nat.le_of_mul_le_mul_right b (by positivity)

theorem paid : Summable (mass bad) := by
  have z : Summable (fun h : ℕ => 1/((h:ℝ)+1)^2) := by
    simpa using (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by decide : 1<2))
  apply Summable.of_nonneg_of_le (fun i => by unfold mass;positivity) _ z
  intro i
  unfold mass
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast cap i

theorem low {y j n k m t : ℕ} (f : y<2^(j+1)) (v : y∉bad j)
    (w : j+1≤2^n) (e : k+7*n≤j) (a : m<2^n) (b : t<2^n)
    (h : run y m=run (y%2^(k+1)) t) :
    ∃ i<m, run y i%2=1 ∧ 3*run y i+1<2^(8*n) := by
  by_contra! q
  apply v
  exact Finset.mem_biUnion.mpr ⟨(n,k),Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by dsimp;omega),
      Finset.mem_range.mpr (by dsimp;omega)⟩,w,e⟩,Finset.mem_biUnion.mpr
    ⟨m,Finset.mem_range.mpr a,Finset.mem_biUnion.mpr ⟨t,Finset.mem_range.mpr b,
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr f,h,q⟩⟩⟩⟩

#print axioms spread
#print axioms one
#print axioms count
#print axioms cap
#print axioms paid
#print axioms low
end
end StripLowOdd
