-- Lean 4.30.0-rc2. No initial bit-length hypothesis beyond source fit and broad width.
import IslandPortWeightCore
namespace IslandPortWeightActual
open StripMeetFan StripPostClock IslandPortMenuFee CrossScale Clock24 Classical
open IslandPortWeightCore IslandPortRealMenu
noncomputable section
variable (S : Pool)
def Fit := ∀ u, S u ⊆ Finset.range (2^(u+1))
theorem count (T : Pool) (B W r z : ℕ) (q : Key) :
    sumAt S T B W r z q =
    (((T (B+W-1)).filter fun y => y%2^B=r).filter fun y =>
      run y (B+W+W)∈fan S B W r z q).card := by
  unfold sumAt freq
  rw [← Finset.sum_card_fiberwise_eq_card_filter _ _ (fun y => run y (B+W+W))]
  simp only [Finset.filter_filter]
theorem on {B W : ℕ} (l : Fit S) (w : 384≤W) (b : B+W≤W^8+1)
    (d : W^8+1<2^bits W) (r z : ℕ) (q : Key) : active S B W r z q := by
  have h : 2^bits W ≤ L W := by
    unfold L limit
    apply (Nat.le_div_iff_mul_le (by decide : 0<2)).mpr
    rw [← pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by unfold bits unit;omega)
  unfold active
  rw [count]
  apply (Finset.card_le_card (Finset.filter_subset _ _)).trans_lt
  apply (Finset.card_le_card (Finset.filter_subset _ _)).trans_lt
  apply (Finset.card_le_card (l _)).trans_lt
  rw [Finset.card_range]
  exact Nat.pow_lt_pow_right (by decide) (by omega)
theorem point {B W k r x : ℕ} {q : Key}
    (l : Fit S) (w : 384≤W) (b : B+W≤W^8+1) (d : W^8+1<2^bits W)
    (s : k+1≤B) (e : q∈keys W) (m : x∈fan S B W r (r%2^(k+1)) q) :
    P W*freq (core S) B W r x ≤ sumAt S (core S) B W r (r%2^(k+1)) q := by
  by_cases p : freq (core S) B W r x=0
  · simp [p]
  obtain ⟨y,hy⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero p)
  obtain ⟨a,f,g⟩ := Finset.mem_filter.mp hy
  have j := Finset.mem_range.mp (l _ (sub S _ a))
  have v := inside S W j a (by omega) (by omega) (k:=k) (u:=B+W-1)
    (by omega) le_rfl (by omega) e
  dsimp only at v
  rw [show B+W-1+1=B+W by omega,Nat.add_sub_cancel,Nat.mod_eq_of_lt
    (show y<2^(B+W) by rwa [show B+W-1+1=B+W by omega] at j),f,g] at v
  rw [← f,Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 s)] at m ⊢
  rw [f] at m ⊢
  exact v (on S l w b d _ _ _) m
theorem portion {B W k r d t a : ℕ}
    (l : Fit S) (w : 384≤W) (b : B+W≤W^8+1) (broad : W^8+1<2^bits W)
    (s : k+1≤B) (e : (d,t,a)∈keys W) :
    let F := fan S B W r (r%2^(k+1)) (d,t,a)
    limit W^2*(∑ x∈F.filter (fun x => Safe (limit W) x d), freq (core S) B W r x)
      ≤ 6*sumAt S (core S) B W r (r%2^(k+1)) (d,t,a) := by
  intro F
  let U := F.filter fun x => Safe (limit W) x d
  let T := sumAt S (core S) B W r (r%2^(k+1)) (d,t,a)
  have h : ∀ x∈F, run x d=run (r%2^(k+1)) t ∧ odds x d=a :=
    fun _ hx => (Finset.mem_filter.mp hx).2
  have z : d<limit W := Finset.mem_range.mp (Finset.mem_product.mp e).1
  have u : U.card≤6*limit W^2 := by
    apply (IslandPortFanDrop.bound h).trans
    nlinarith only [Nat.mul_le_mul_right (limit W) z.le,
      Nat.one_le_pow 2 (limit W) (by omega)]
  have v : P W*(∑ x∈U,freq (core S) B W r x) ≤ U.card*T := by
    rw [Finset.mul_sum]
    apply (Finset.sum_le_card_nsmul _ _ T _).trans_eq (smul_eq_mul ..)
    exact fun x hx => point S l w b broad s e (Finset.mem_filter.mp hx).1
  apply Nat.le_of_mul_le_mul_left _ (show 0<limit W^2 by unfold limit;positivity)
  rw [← mul_assoc,← pow_add,show limit W^(2+2)=P W by
        unfold limit P;rw [← pow_mul,mul_comm],← mul_assoc,mul_comm (limit W^2) 6]
  exact v.trans (Nat.mul_le_mul_right _ u)
#print axioms portion
#print axioms count
#print axioms point
end
end IslandPortWeightActual
