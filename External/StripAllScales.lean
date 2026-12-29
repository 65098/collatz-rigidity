-- Lean 4.30.0-rc2. Adapted from StripAllScales. Only kept edges need covering.
import GuardClockShift
import StripClockCost
namespace StripAllScales
open GuardClockBands GuardClockMeshCut GuardClockPortFloor GuardClockReuse IslandPortTower
open GuardClockOneBand StripMesh GateTest Filter Classical IslandLadderLog IslandPortJoint GuardRunStack
noncomputable section

open StripClockCost (keep loss lossPaid partition)
open StripClock (span)

def NormalEdge (h n y z : ℕ) := ∃ x<2*2^h, keep h x ∧
  Pair h (step h) (h-(n+step h)) ((h-n).sqrt^2) x y z

theorem ordinary {h n y z : ℕ} (g : NormalEdge h n y z) : Edge h n y z := by
  obtain ⟨x,l,b,r⟩ := g
  exact ⟨x,l,b.1,r⟩

structure Plan (h n : ℕ) where
  Y : Finset ℕ
  Z : Finset ℕ
  w : ℕ → ℝ
  u : ℕ → ℝ
  pos : ∀ i, 0≤w i
  nn : ∀ i, 0≤u i
  hit : ∀ y z, NormalEdge h n y z → (0<w y → y∈Y) ∧ (0<u z → z∈Z) ∧ 1≤w y+u z

def size {h n : ℕ} (c : Plan h n) := (∑ y ∈ c.Y, c.w y)+(∑ z ∈ c.Z, c.u z)
def expense {h n : ℕ} (c : Plan h n) :=
  (6*step h+2:ℝ)*(span h:ℝ)*(size c / 2^n) / (h-n).sqrt

theorem all : ∃ C : ℝ, 0≤C ∧ ∀ h n, Fits h n → ∀ c : Plan h n,
    rate keep h ≤ C*expense c := by
  obtain ⟨C,p,w⟩ := IslandPortCharge.price
  refine ⟨C,p,fun h n f c => ?_⟩
  let d := h-(n+step h)
  let m := (h-n).sqrt
  have a := f.2.2
  have e := f.2.1
  have r : m^2≤d+step h := by
    rw [show d+step h=h-n by unfold d;omega,pow_two];exact Nat.sqrt_le _
  have t : 0<step h := Nat.mul_pos (by decide : 0<32768) (Nat.succ_pos _)
  have l : 1≤m := Nat.sqrt_le_sqrt (by omega : 1≤h-n)
  have v := StripNarrow.weighted (by unfold d;omega : d+8*step h≤h) t f.1.2 r (2*2^h)
    (keep h) c.w c.u c.pos c.nn c.Y c.Z (fun x u g => by
      obtain ⟨y,z,_,_,_,q⟩ := universal u g.1 n f
      exact ⟨fun e => g.2 (.inl e),fun e => g.2 (.inr e),y,z,q,c.hit y z ⟨x,u,g,q⟩⟩)
  have nn : 0≤size c := add_nonneg (Finset.sum_nonneg fun _ _ => c.pos _)
    (Finset.sum_nonneg fun _ _ => c.nn _)
  have q := mul_le_mul_of_nonneg_left v (Nat.cast_nonneg (α:=ℝ) m)
  have z := mul_le_mul_of_nonneg_right (w _ _ _ l r)
    (mul_nonneg (Nat.cast_nonneg (α:=ℝ) (span h)) nn)
  have mp : (0:ℝ)<m := by exact_mod_cast l
  change (m:ℝ)*_ ≤ (m:ℝ)*(_*(span h:ℝ)*size c) at q
  unfold rate expense
  change _ ≤ C*((6*step h+2:ℝ)*(span h:ℝ)*(size c / 2^n) / m)
  rw [← mul_div_assoc ((6*step h+2:ℝ)*(span h:ℝ))]
  rw [show (2:ℝ)^h=2^(d+step h)*2^n by rw [← pow_add,show d+step h+n=h by unfold d;omega]]
  field_simp
  linarith only [q,z]

theorem unavoidable (bad : ∃ x, 0<x ∧ ¬Converges x) :
    ∃ δ : ℝ, 0<δ ∧ ∀ b : ℕ → ℝ, (∀ h, 0≤b h) → Summable b →
    ∃ K : ℕ, ∀ k≥K, Good k → ∃ S : Finset ℕ, S⊆zone k ∧
      δ≤costOf S ∧ δ*k.sqrt≤S.card ∧
      ∀ h∈S, 0<rate keep h ∧ ∀ n, Fits h n → ∀ c : Plan h n, b h < expense c := by
  obtain ⟨C,p,w⟩ := all
  obtain ⟨B,q,v⟩ := upper
  obtain ⟨ε,e,g⟩ := StripMesh.forced bad
  obtain ⟨N,a⟩ := eventually_atTop.mp g
  refine ⟨ε/2/B,by positivity,fun b u s => ?_⟩
  let f := fun h => loss h+C*b h
  have o : Summable f := lossPaid.add (s.mul_left C)
  obtain ⟨J,t⟩ := eventually_atTop.mp ((tendsto_sum_nat_add f).eventually
    (gt_mem_nhds (show (0:ℝ)<ε/2 by linarith)))
  refine ⟨N+J+2,fun k l r => ?_⟩
  let S := (zone k).filter fun h => C*b h<rate keep h
  have lo : ε ≤ ∑ h ∈ zone k, LeakSeries.term h := by
    unfold zone;rw [Finset.sum_Ico_eq_sum_range,Nat.add_sub_cancel_left]
    exact a k (by omega) r
  have y : (∑ i ∈ zone k, f i)<ε/2 := by
    unfold zone
    rw [Finset.sum_Ico_eq_sum_range]
    simp_rw [add_comm (k+1)]
    exact lt_of_le_of_lt (((summable_nat_add_iff (k+1)).mpr o).sum_le_tsum _
      (fun i _ => add_nonneg (by unfold loss rate;positivity) (mul_nonneg p (u _)))) (t _ (by omega))
  have m : ε/2/B≤costOf S := by
    have z : (∑ i ∈ zone k, LeakSeries.term i) ≤
        ∑ i ∈ zone k, (f i+if C*b i<rate keep i then B*price i else 0) := by
      apply Finset.sum_le_sum
      intro i h
      have := (Finset.mem_Ico.mp h).1
      apply (partition i).trans
      unfold f
      rw [add_assoc]
      apply add_le_add le_rfl
      split
      · have e : rate keep i ≤ rate src i := by
          unfold rate;apply div_le_div_of_nonneg_right _ (by positivity)
          apply Nat.cast_le.mpr
          unfold PrimitiveRoots.tally;apply HubVariance.mono
          intro x _
          by_cases a : keep i x
          · simp [WordCover.bit,a,a.1]
          simp [WordCover.bit,a]
        exact (e.trans (v i (by omega))).trans (le_add_of_nonneg_left (mul_nonneg p (u i)))
      rename_i n
      simpa using le_of_not_gt n
    rw [Finset.sum_add_distrib,← Finset.sum_filter,← Finset.mul_sum] at z
    unfold costOf S
    rw [div_le_iff₀ q,mul_comm];linarith
  refine ⟨S,Finset.filter_subset _ _,m,?_,?_⟩
  · apply (mul_le_mul_of_nonneg_right m (Nat.cast_nonneg _)).trans
    unfold costOf
    rw [Finset.sum_mul]
    apply le_trans _ (by simp : (∑ _i ∈ S, (1:ℝ)) ≤ _)
    apply Finset.sum_le_sum
    intro i h
    have z := (Finset.mem_Ico.mp (Finset.mem_filter.mp h).1).1
    have j := Nat.sqrt_le_sqrt (by omega : k≤ i-1)
    have o : 1≤k.sqrt := Nat.sqrt_le_sqrt (by omega : 1≤k)
    have d : (0:ℝ)<(i-1).sqrt := by exact_mod_cast (by omega : 0<(i-1).sqrt)
    unfold price
    rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ d,one_mul]
    exact_mod_cast j
  intro h m
  have j := (Finset.mem_filter.mp m).2
  refine ⟨lt_of_le_of_lt (mul_nonneg p (u h)) j,fun n l c => ?_⟩
  exact lt_of_not_ge fun r => j.not_ge ((w h n l c).trans (mul_le_mul_of_nonneg_left r p))
#print axioms all
#print axioms unavoidable
end
end StripAllScales

