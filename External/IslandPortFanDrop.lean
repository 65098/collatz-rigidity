-- Lean 4.30.0-rc2. Distinct intermediate states, with no independence assumption.
import StripMeetFan
import IslandPortRealMenu
namespace IslandPortFanDrop
open StripPostClock StripMeetFan IslandPortRealMenu OddCharge CrossScale Clock24 Classical
noncomputable section

theorem bound {A : Finset ℕ} {L d z a : ℕ}
    (h : ∀ x∈A, run x d=z ∧ odds x d=a) :
    (A.filter (fun x => Safe L x d)).card ≤ 2*(2*(d*L)+1) := by
  let R := Finset.range (2*(d*L)+1)
  let Z := 2^d*z/3^a
  have sub : A.filter (fun x => Safe L x d) ⊆ R ∪ R.image (fun e => Z-e) := by
    intro x hx
    obtain ⟨hx,p⟩ := Finset.mem_filter.mp hx
    obtain ⟨u,v⟩ := h x hx
    rcases near p with b|b
    · exact Finset.mem_union_left _ (Finset.mem_range.mpr (by omega))
    have m := ordered x d
    unfold top base at m
    unfold top at b
    rw [u,v] at m b
    have l : x≤Z := (Nat.le_div_iff_mul_le (by positivity)).mpr (by rw [mul_comm];exact m)
    have r : Z≤x+2*(d*L) := Nat.le_of_mul_le_mul_left
      ((Nat.mul_div_le (2^d*z) (3^a)).trans b) (by positivity)
    exact Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨Z-x,Finset.mem_range.mpr (by omega),by omega⟩)
  exact (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
    ((Nat.add_le_add_left Finset.card_image_le _).trans (by simp [R,two_mul])))

theorem fraction {S : Pool} {B W r z d t a : ℕ} (l : d<limit W)
    (p : radius W≤(fan S B W r z (d,t,a)).card) :
    let F := fan S B W r z (d,t,a)
    (F.filter (fun x => Safe (limit W^2) x d)).card * limit W^2 ≤ 6*F.card := by
  let F := fan S B W r z (d,t,a)
  have h : ∀ x∈F, run x d=run z t ∧ odds x d=a :=
    fun _ hx => (Finset.mem_filter.mp hx).2
  have e : limit W^5=radius W := by unfold limit radius;rw [← pow_mul,mul_comm]
  have b : 2*(2*(d*limit W^2)+1)≤6*limit W^3 := by
    have v := Nat.mul_le_mul_right (limit W^2) l.le
    have u : 1≤limit W^3 := Nat.one_le_pow _ _ (by omega)
    nlinarith only [v,u]
  dsimp only
  calc
    _ ≤ 6*limit W^3*limit W^2 := Nat.mul_le_mul_right _ ((bound h).trans b)
    _ = 6*radius W := by rw [← e];ring
    _ ≤ _ := Nat.mul_le_mul_left _ p

theorem witness {x d L : ℕ} (h : ¬ Safe L x d) :
    ∃ i<d, run x i%2=1 ∧ L*(3*run x i+1)<x := by
  unfold Safe at h
  push Not at h
  exact h
#print axioms fraction
#print axioms witness
end
end IslandPortFanDrop
