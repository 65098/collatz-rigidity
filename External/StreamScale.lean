import StreamLanding
namespace StreamScale
open Finset Classical RapidWeights StreamWindow Filter Topology TimedClock
noncomputable section

theorem eventual {m : ℕ} (p : 1≤m) :
    ∀ᶠ M in atTop, ∀ H, (bits M)^12 ≤ H → H ≤ 2^RapidCut.bottom (bits M) → Window M H m := by
  filter_upwards [eventually_gt_atTop 0,RapidLimit.large.eventually
    (eventually_ge_atTop (2^60+5000*m+2^(4*m+5)+2))] with M a h
  intro H l u
  have e := Nat.zero_le (2^(4*m+5))
  have v : 5000*m ≤ M.log2 := by unfold bits at h;omega
  have w : 2^(4*m+5) ≤ bits M := by omega
  refine ⟨a,p,v,w.trans ((Nat.le_self_pow (by decide) _).trans l),?_⟩
  apply u.trans_lt
  unfold StreamClock.low
  apply Nat.pow_lt_pow_right (by decide)
  have f := RapidBudget.room (by omega : 2^60 ≤ bits M)
  unfold bits at *
  omega

theorem scaled {c M N : ℕ} (p : 0<M) (a : (N:ℝ)/M < 1/((c:ℝ)+1)) : (c+1)*N < M := by
  rw [div_lt_div_iff₀ (by positivity) (by positivity),one_mul] at a
  rw [mul_comm];exact_mod_cast a

theorem small (c : ℕ) :
    ∃ D : ℕ, 0<D ∧ ∀ᶠ M in atTop, ∀ H, (bits M)^12 ≤ H → H ≤ 2^RapidCut.bottom (bits M) →
      ∀ Z ⊆ targets H, D*Z.card ≤ H → c*LoadSum.weight M H Z < M := by
  obtain ⟨m,D,p,q,g⟩ := StreamLanding.uniform (1/((c:ℝ)+1)) (by positivity)
  refine ⟨D,q,?_⟩
  filter_upwards [eventual p] with M u
  intro H l h Z s b
  have w := u H l h
  have a := g M H w Z s b
  have t := scaled w.pos a
  have sub : pool M H Z ⊆ block (StreamLanding.through H Z) M := by
    intro x v
    obtain ⟨z,r,f⟩ := mem_biUnion.mp v
    obtain ⟨i,j,_,k⟩ := mem_filter.mp f
    exact mem_filter.mpr ⟨i,StreamLanding.member
      ((StreamLanding.below w).trans_le (mem_Ico.mp i).1) k r⟩
  unfold LoadSum.weight
  rw [←total]
  exact (Nat.mul_le_mul (Nat.le_succ c) (card_le_card sub)).trans_lt t

theorem rare {Z : ℕ → Finset ℕ} (s : ∀ M, Z M ⊆ targets ((bits M)^12))
    (h : Tendsto (fun M => ((Z M).card:ℝ)/((bits M:ℝ)^12)) atTop (𝓝 0)) :
    Tendsto (fun M => (LoadSum.weight M ((bits M)^12) (Z M):ℝ)/M) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro x q
    exact Eventually.of_forall fun _ => q.trans_le (by positivity)
  intro ε p
  obtain ⟨c,b⟩ := exists_nat_gt (1/ε)
  have v : (0:ℝ)<c := lt_trans (by positivity) b
  obtain ⟨D,u,f⟩ := small c
  have k : (0:ℝ)<D := by exact_mod_cast u
  filter_upwards [f,h.eventually (gt_mem_nhds (show (0:ℝ)<1/D by positivity)),eventually_gt_atTop 0]
    with M l g j
  change ((Z M).card:ℝ)/(bits M:ℝ)^12 < 1/D at g
  have q : 0 < bits M := by unfold bits;omega
  rw [div_lt_div_iff₀ (by positivity) k,one_mul,mul_comm] at g
  have z := l _ le_rfl (LoadRate.fits _) (Z M) (s M) (by exact_mod_cast g.le)
  have r : (c:ℝ)*LoadSum.weight M ((bits M)^12) (Z M) < M := by exact_mod_cast z
  apply lt_trans _ ((one_div_lt p v).mp b)
  rw [div_lt_div_iff₀ (by positivity) v,one_mul,mul_comm]
  exact r
#print axioms rare
end
end StreamScale
