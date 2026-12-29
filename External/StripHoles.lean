-- Lean 4.30.0-rc2. Almost all labels force a same-clock meeting above a typical parent.
import BandGrid
import ForestFill
namespace StripHoles
open GuardSourceBloom PrimitiveRoots SummitResidue GuardSourceTower Classical Filter
open CrossScale Clock24
noncomputable section

def live (h w m x : ℕ) :=
  (Finset.range (2^w)).filter fun r => Bad m ((x+2^(h+1)*r)%2^m)

theorem charge (h w m : ℕ) (S : Finset ℕ) (a : S⊆Finset.range (2^(h+1)))
    (p : m≤h+1+w) :
    (∑ x∈S, (live h w m x).card) ≤ tally (Bad m) (2^m)*2^(h+1+w-m) := by
  let B := (Finset.range (2^m)).filter (Bad m)
  have c : tally (Bad m) (2^m)=B.card := by
    suffices (tally (Bad m) (2^m):ℝ)=B.card by exact_mod_cast this
    unfold B
    rw [GuardArmWalk.asSum,← Finset.sum_boole];simp [WordCover.bit]
  let A := S.sigma (live h w m)
  let z := fun t : (Σ _ : ℕ, ℕ) => t.1+2^(h+1)*t.2
  have low {t : Σ _ : ℕ, ℕ} (l : t∈A) : t.1<2^(h+1) :=
    Finset.mem_range.mp (a (Finset.mem_sigma.mp l).1)
  rw [c,← Finset.card_sigma,← Finset.card_range (2^(h+1+w-m)),← Finset.card_product]
  apply Finset.card_le_card_of_injOn (fun t => (z t%2^m,z t/2^m))
  · intro t l
    obtain ⟨_,b⟩ := Finset.mem_sigma.mp l
    obtain ⟨q,r⟩ := Finset.mem_filter.mp b
    apply Finset.mem_product.mpr
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (Nat.two_pow_pos _)),r⟩,
      Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr ?_)⟩
    have v := Nat.mul_le_mul_left (2^(h+1)) (Finset.mem_range.mp q)
    rw [Nat.mul_succ,← pow_add] at v
    rw [← pow_add,Nat.sub_add_cancel p]
    have := low l
    unfold z;omega
  · intro t u T v e
    have f : z t%2^m=z T%2^m := congrArg Prod.fst e
    have g : z t/2^m=z T/2^m := congrArg Prod.snd e
    have d := Nat.mod_add_div (z t) (2^m)
    rw [f,g,Nat.mod_add_div] at d
    have r := congrArg (·%2^(h+1)) d
    simp only [z,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (low u),Nat.mod_eq_of_lt (low v)] at r
    unfold z at d
    have b := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos (h+1))
      (show 2^(h+1)*T.2=2^(h+1)*t.2 by omega)
    exact Sigma.ext r.symm (heq_of_eq b.symm)

theorem killed {x h w m r : ℕ} (p : m≤h+1+w) (l : r<2^w) (q : r∉live h w m x)
    {y : ℕ} (e : y%2^(h+1+w)=x+2^(h+1)*r) :
    run y m=run (y+1) m := by
  by_contra u
  apply q
  have b := SummitResidue.project u
  rw [← Nat.mod_mod_of_dvd y (Nat.pow_dvd_pow 2 p),e] at b
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr l,b⟩

def labels (h w x : ℕ) :=
  (Finset.range (2^w)).filter fun r => Ext DepthPool.pool w r h x

theorem sub {h w m x : ℕ} (p : m≤h+1+w) : labels h w x ⊆ live h w m x := by
  intro r v
  obtain ⟨a,j,_,y,t,e⟩ := Finset.mem_filter.mp v
  have g := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp t).1).1).2.1.1.2
  by_contra u
  exact StripIntercept.never (fun q => g.2 (q.mp g.1)) m m (killed p (Finset.mem_range.mp a) u e)

def excess (w k : ℕ → ℕ) (L : ℕ → ℝ) (h : ℕ) :=
  (Finset.range (2^(h+1))).filter fun x => 2^(w h)<L h*((live h (w h) ((k h)^2) x).card:ℝ)

theorem paid (w k : ℕ → ℕ) (L : ℕ → ℝ) (s : Summable (fun h => L h/(k h:ℝ)))
    (u : ∀ᶠ h in atTop, 0<k h ∧ (k h)^2≤h+1+w h ∧ 0≤L h) :
    Summable (mass (excess w k L)) := by
  obtain ⟨C,b,v⟩ := ActiveWalk.allBad
  apply Summable.of_norm_bounded_eventually (s.mul_left C)
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [u] with h g
  obtain ⟨p,t,l⟩ := g
  rw [Real.norm_of_nonneg (by unfold mass;positivity)]
  let S := excess w k L h
  let m := (k h)^2
  have a : (S.card:ℝ)*2^(w h) ≤ L h*
      ((tally (Bad m) (2^m):ℝ)*2^(h+1+w h-m)) := by
    calc
      _ = ∑ _x∈S, (2:ℝ)^(w h) := by simp
      _ ≤ ∑ x∈S, L h*((live h (w h) m x).card:ℝ) :=
        Finset.sum_le_sum (fun _ e => (Finset.mem_filter.mp e).2.le)
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        apply mul_le_mul_of_nonneg_left _ l
        exact_mod_cast charge h (w h) m S (Finset.filter_subset _ _) t
  have r := v (k h) p
  change (k h:ℝ)*((tally (Bad m) (2^m):ℝ)/2^m)≤C at r
  have pos : (0:ℝ)<k h := by exact_mod_cast p
  have d : (S.card:ℝ)/2^(h+1) ≤ L h*((tally (Bad m) (2^m):ℝ)/2^m) := by
    have e : (2:ℝ)^(h+1+w h-m) = 2^(h+1)*2^(w h)/2^m := by
      rw [eq_div_iff (by positivity),← pow_add,Nat.sub_add_cancel t,pow_add]
    rw [e] at a
    apply le_of_mul_le_mul_right _ (by positivity : 0<(2:ℝ)^(h+1)*2^(w h))
    exact le_trans (by field_simp;exact le_rfl : _≤(S.card:ℝ)*2^(w h))
      (a.trans_eq (by ring))
  apply d.trans
  rw [← mul_div_assoc C,le_div_iff₀ pos]
  linarith only [mul_le_mul_of_nonneg_left r l]
#print axioms killed
#print axioms sub
#print axioms paid
end
end StripHoles
