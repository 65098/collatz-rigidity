import FloorTV
import FloorInvariant

/-! The distribution has an atom at every positive least representative,
and only at such representatives. -/
namespace FloorLaw
open Finset Filter Topology FloorCanonical Classical CrossScale Q3ShellCount
noncomputable section

theorem lower_bound {P : ℕ → Prop} (a : ∀ x, P (T x) ↔ P x)
    (e : ∃ x, 0<x ∧ P x) : 0 < density P := by
  obtain ⟨c,K,q⟩ := FloorInvariant.lower (P:=P) (fun x _ => (a x).symm) e
  have v : 1 ≤ (c:ℝ)*density P := by
    apply ge_of_tendsto ((law a).const_mul (c:ℝ))
    filter_upwards [eventually_ge_atTop K] with h u
    rw [freq,←mul_div_assoc,one_le_div (by positivity)]
    unfold FloorInvariant.num at q
    exact_mod_cast q h u
  by_contra! t
  exact (show (0:ℝ)<1 by norm_num).not_ge
    (v.trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) t))

theorem occupied {P : ℕ → Prop} {h : ℕ} (p : 0 < freq P h) :
    ∃ x, 0<x ∧ P x := by
  unfold freq at p
  rw [lt_div_iff₀ (by positivity),zero_mul] at p
  obtain ⟨x,b⟩ := card_pos.mp (Nat.cast_pos.mp p)
  obtain ⟨m,t⟩ := mem_filter.mp b
  exact ⟨x,(Nat.two_pow_pos _).trans_le (mem_Ico.mp m).1,t⟩

theorem support (y : ℕ) : 0 < mass y ↔ 0<y ∧ least y = y := by
  have u := law (P:=fun x => least x=y) (by intro x; dsimp; rw [stable])
  constructor
  · intro p
    obtain ⟨h,v⟩ := (u.eventually (lt_mem_nhds p)).exists
    obtain ⟨x,d,t⟩ := occupied v
    obtain ⟨q,g,_⟩ := spec d
    subst y
    exact ⟨q,((eq_iff d q).mpr g).symm⟩
  rintro ⟨p,b⟩
  exact lower_bound (P:=fun x => least x=y) (by intro x; simp [stable]) ⟨y,p,b⟩

theorem one : least 1=1 := by
  obtain ⟨p,_,u⟩ := spec (by decide : 0<1)
  exact le_antisymm (u _ (by decide : 0<1) ⟨0,0,rfl⟩) p

theorem reaches {x : ℕ} (p : 0<x) : least x = 1 ↔ GateTest.Converges x := by
  rw [←one,eq_iff p (by decide)]
  constructor
  · rintro ⟨i,j,e⟩
    apply (WordCover.reach x i).mpr
    rw [e]
    exact (WordCover.reach 1 j).mp ⟨0,rfl⟩
  rintro ⟨i,e⟩
  exact ⟨i,0,e⟩

theorem criterion : mass 1 = 1 ↔ ∀ x, 0<x → GateTest.Converges x := by
  constructor
  · intro v x p
    apply (reaches p).mp
    by_contra d
    obtain ⟨r,w,_⟩ := spec p
    have g := (support (least x)).mpr ⟨r,((eq_iff p r).mpr w).symm⟩
    have b := full.summable.sum_le_tsum ({least x,1} : Finset ℕ) (fun y _ => positive y)
    rw [full.tsum_eq,sum_insert (by simpa using d),sum_singleton,v] at b
    linarith
  intro g
  have b : ∀ y, y≠1 → mass y=0 := by
    intro y e
    by_contra d
    obtain ⟨p,m⟩ := (support y).mp (lt_of_le_of_ne (positive y) (Ne.symm d))
    exact e (m.symm.trans ((reaches p).mpr (g y p)))
  exact (tsum_eq_single 1 b).symm.trans full.tsum_eq

#print axioms support
#print axioms criterion
end
end FloorLaw
