import FuseStatic
namespace FuseSieve
open Finset Classical GateTest CrossScale HeightGain FuseFamily FuseSchedule
open FuseStatic FuseMass ResidueHarmonic Filter Topology
noncomputable section

abbrev Budget := ℕ → ℕ × ℕ → ℕ
def survives (k : ℕ) (J : Budget) (y : ℕ) :=
  together (tags k) k y ∧ ∀ i ∈ tags k, ¬ Safe (J y i) (FuseFamily.map i y)

def pending (n k D C M Q m : ℕ) (J : Budget) :=
  (sites n k D C M Q m).filter (survives k J)

def cost (n k D C M Q m : ℕ) (J : Budget) :=
  ∑ y ∈ pending n k D C M Q m J, 1/(y:ℝ)

def err (M k : ℕ) := 4*(2*(M:ℝ)+2)*rate (tags k) k

theorem decay (M : ℕ) : Tendsto (err M) atTop (𝓝 0) := by
  simpa [err] using vanishes.const_mul (4*(2*(M:ℝ)+2))

variable {n k D C M Q m : ℕ}

theorem bound (d : k*k+k ≤ n) (u : M ≤ k) (D C Q m : ℕ) :
    ∃ H ≥ 2, ∀ I ≥ H, ∀ J : Budget, mass n k D C (fun _ => I) M Q m ≤
      cost n k D C M Q m J + ((k:ℝ)+1)*err M k := by
  obtain ⟨H,g,p⟩ := finish d u D C Q m
  refine ⟨H,g,?_⟩
  intro I a J
  have sub : retain (tags k) n k D C (fun _ => I) M Q m ⊆ pending n k D C M Q m J := by
    intro y Y
    obtain ⟨Z,t⟩ := mem_filter.mp Y
    rw [p I a] at Z
    obtain ⟨v,b⟩ := mem_filter.mp Z
    refine mem_filter.mpr ⟨v,t,?_⟩
    rintro i l ⟨j,f,_⟩
    exact b ((labels t i l).mpr ⟨j,f⟩)
  apply (upper (tags k) d u).trans
  apply add_le_add
  · exact sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)
  unfold err
  exact le_of_eq (by ring)

theorem rectangle {J : Budget} {y : ℕ} (Y : y ∈ pending n k D C M Q m J)
    (h c : ℕ) (a : h < width k) (b : c < width k) :
    run y k = run (3^h*y+c) k ∧ ¬Safe (J y (h,c)) (3^h*y+c) := by
  obtain ⟨_,f,g⟩ := mem_filter.mp Y
  have t : (h,c) ∈ tags k := mem_product.mpr ⟨mem_range.mpr a,mem_range.mpr b⟩
  exact ⟨f _ t,g _ t⟩

def genuine (n k D C M Q m : ℕ) := (sites n k D C M Q m).filter fun y =>
  together (tags k) k y ∧ ∀ i ∈ tags k, ¬Converges (FuseFamily.map i y)

theorem stabilize (n k D C M Q m : ℕ) :
    ∃ H ≥ 2, ∀ L ≥ H, pending n k D C M Q m (fun _ _ => L) =
      genuine n k D C M Q m := by
  let U := (sites n k D C M Q m) ×ˢ tags k
  let f := fun p : ℕ × ℕ × ℕ => FuseFamily.map p.2 p.1
  obtain ⟨H,g,e⟩ := FluxHeight.finiteHeight (U.sup f)
  refine ⟨H,g,fun L l => ?_⟩
  apply filter_congr
  intro y Y
  refine and_congr_right fun _ => ?_
  constructor
  · intro p i I q
    have a : (y,i) ∈ U := mem_product.mpr ⟨Y,I⟩
    exact p i I (monoHeight l (e _ (le_sup (f:=f) a) q))
  rintro p i I ⟨j,t,_⟩
  exact p i I ⟨j,t⟩
#print axioms bound
end
end FuseSieve
