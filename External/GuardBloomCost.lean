-- Lean 4.30.0-rc2. One missing digit block per rejected root, no union over its value.
import DepthTree
namespace GuardBloomCost
open GuardSourceBloom GuardSourceTower GuardSourceGrid Classical
noncomputable section

def Fits (S : ℕ → Finset ℕ) := ∀ h, S h⊆Finset.range (2^(h+1))
def lost (S : ℕ → Finset ℕ) (w h : ℕ) := S h \ nextRow S w h
def pick (S : ℕ → Finset ℕ) (w h x : ℕ) :=
  if q : ∃ r<2^w, ¬Ext S w r h x then Classical.choose q else 0
def mark (S : ℕ → Finset ℕ) (w h x : ℕ) := x+2^(h+1)*pick S w h x
def gaps (S : ℕ → Finset ℕ) (w h : ℕ) := (lost S w h).image (mark S w h)
def total (S : ℕ → Finset ℕ) (H : ℕ) := ∑ h∈Finset.range H, mass S h
def cost (w d : ℕ) : ℝ := d*((w+1:ℕ):ℝ)*2^w

variable {S : ℕ → Finset ℕ} {w h x : ℕ}
theorem spec (b : x∈lost S w h) :
    pick S w h x<2^w ∧ ¬Ext S w (pick S w h x) h x := by
  obtain ⟨a,c⟩ := Finset.mem_sdiff.mp b
  have q : ∃ r<2^w, ¬Ext S w r h x := by
    by_contra! p;exact c (Finset.mem_filter.mpr ⟨a,p⟩)
  unfold pick;rw [dif_pos q];exact Classical.choose_spec q

theorem back (u : Fits S) (b : x∈lost S w h) : mark S w h x%2^(h+1)=x := by
  rw [mark,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt
    (Finset.mem_range.mp (u h (Finset.mem_sdiff.mp b).1))]

theorem cap (u : Fits S) (w H x : ℕ) :
    ((Finset.range H).filter fun i => x%2^(i+1+w)∈gaps S w i).card ≤ w+1 := by
  let V := (Finset.range H).filter fun i => x%2^(i+1+w)∈gaps S w i
  by_cases a : V.Nonempty
  · let i := V.min' a
    obtain ⟨z,b,e⟩ := Finset.mem_image.mp (Finset.mem_filter.mp (V.min'_mem a)).2
    have sub : V ⊆ Finset.Ico i (i+(w+1)) := by
      intro j t
      refine Finset.mem_Ico.mpr ⟨V.min'_le j t,?_⟩
      by_contra! l
      obtain ⟨y,d,f⟩ := Finset.mem_image.mp (Finset.mem_filter.mp t).2
      have v := back u d
      rw [f,Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega))] at v
      apply (spec b).2
      refine ⟨j,by omega,y,(Finset.mem_sdiff.mp d).1,?_⟩
      rw [← v,Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega)),← e];rfl
    exact (Finset.card_le_card sub).trans (by simp)
  change V.card ≤ _
  simp [Finset.not_nonempty_iff_eq_empty.mp a]

theorem bill (u : Fits S) (w H : ℕ) : total (lost S w) H ≤ ((w+1:ℕ):ℝ)*2^w := by
  let A := Finset.range (2^(H+w))
  have b (i) (a : i∈Finset.range H) :
      mass (lost S w) i * 2^H ≤ ∑ x∈A, if x%2^(i+1+w)∈gaps S w i then (1:ℝ) else 0 := by
    have p : i+1≤H := Finset.mem_range.mp a
    have d : gaps S w i⊆Finset.range (2^(i+1+w)) := by
      intro y m
      obtain ⟨z,v,rfl⟩ := Finset.mem_image.mp m
      have q := Nat.mul_le_mul_left (2^(i+1)) (spec v).1
      rw [Nat.mul_succ,← pow_add] at q
      have := Finset.mem_range.mp (u _ (Finset.mem_sdiff.mp v).1)
      apply Finset.mem_range.mpr;unfold mark;omega
    have c : (gaps S w i).card=(lost S w i).card :=
      Finset.card_image_iff.mpr fun x v y g e =>
        (back u v).symm.trans ((congrArg (·%2^(i+1)) e).trans (back u g))
    have z := GuardSourceTower.lift d (Nat.add_le_add_right p w)
    rw [c,Nat.add_sub_add_right] at z
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
    unfold mass
    rw [div_mul_eq_mul_div,mul_div_assoc,← show (2:ℝ)^(H-(i+1))=2^H/2^(i+1) by
        rw [eq_div_iff (by positivity),← pow_add,Nat.sub_add_cancel p]]
    exact_mod_cast z
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ)<2^H)
  unfold total
  rw [Finset.sum_mul]
  apply (Finset.sum_le_sum b).trans
  rw [Finset.sum_comm]
  apply le_trans _ (by simp [A,pow_add];ring_nf;exact le_rfl : (∑ _x∈A, ((w+1:ℕ):ℝ))≤_)
  apply Finset.sum_le_sum
  intro x _
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast cap u w H x

theorem trim (u : Fits S) (w d H : ℕ) :
    total S H ≤ total (rows S w d) H + cost w d := by
  induction d with
  | zero => simp [rows,cost]
  | succ d ih =>
    let A := rows S w d
    have v := bill (S:=A) (fun h => (GuardSourceGrid.sub S w d h).trans (u h)) w H
    have t : total A H=total (nextRow A w) H+total (lost A w) H := by
      unfold total;rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro h _
      unfold mass lost
      rw [← add_div,← Nat.cast_add,add_comm (nextRow A w h).card,
        Finset.card_sdiff_add_card_eq_card (show nextRow A w h⊆A h from Finset.filter_subset _ _)]
    change total S H ≤ total (nextRow A w) H+cost w (d+1)
    change total S H ≤ total A H+cost w d at ih
    unfold cost at *;push_cast at *;nlinarith

theorem fitsPool : Fits DepthPool.pool := by
  intro h x p
  have := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp p).1).1).1
  rwa [pow_succ']
#print axioms cap
#print axioms bill
#print axioms trim
end
end GuardBloomCost
