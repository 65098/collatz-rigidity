import SieveRank
import Mathlib.Data.Nat.Choose.Central
namespace Q2Audit
open RankAudit RankAudit.Clock Finset
noncomputable section

def codes (t r : ℕ) : Finset ℕ :=
  (range (2^(t+1))).filter fun z => clock z t = r ∧ run z t%2=1

theorem codeMod (z t r : ℕ) :
    z%2^(t+1) ∈ codes t r ↔ clock z t = r ∧ run z t%2=1 := by
  obtain ⟨a,b⟩ := lift_run t (z%2^(t+1)) (2*(z/2^(t+1)))
  rw [← mul_assoc,← pow_succ,Nat.mod_add_div] at a b
  rw [codes,mem_filter,b,a,mul_left_comm (3^_)]
  have := Nat.mod_lt z (by positivity : 0 < 2^(t+1))
  rw [mem_range]
  omega

def oddCodes (t r : ℕ) := (codes (t+1) (r+1)).filter fun z => z%2=1

theorem oddCount (t r : ℕ) : (oddCodes t r).card = (codes t r).card := by
  let m := 2^(t+1)
  have mp : 0 < m := by unfold m;positivity
  have co : m.Coprime 3 := (by decide : Nat.Coprime 2 3).pow_left _
  let f := fun z : ℕ => (3*z+2)%m
  have inj : Set.InjOn f (↑(range m)) := by
    intro z hz w hw eq
    have he : 3*z+2 ≡ 3*w+2 [MOD m] := eq
    have e : z%m=w%m := Nat.ModEq.cancel_left_of_coprime co
      (Nat.ModEq.add_right_cancel (Nat.ModEq.refl 2) he)
    rwa [Nat.mod_eq_of_lt (mem_range.mp hz),Nat.mod_eq_of_lt (mem_range.mp hw)] at e
  have full : (range m).image f = range m := by
    refine eq_of_subset_of_card_le ?_ (card_image_iff.mpr inj).ge
    intro x hx
    obtain ⟨z,_,rfl⟩ := mem_image.mp hx
    exact mem_range.mpr (Nat.mod_lt _ mp)
  have iff' (z : ℕ) : 2*z+1 ∈ oddCodes t r ↔ z < m ∧ f z ∈ codes t r := by
    have st : step (2*z+1) = 3*z+2 := by unfold step;split <;> omega
    have e : run (2*z+1) (t+1) = run (3*z+2) t := by simp [run,Function.iterate_succ_apply,st]
    unfold f m
    rw [oddCodes,mem_filter,codeMod,codes,mem_filter,mem_range,clock,st,e,pow_succ' 2 (t+1)]
    omega
  refine card_bij (fun z _ => f (z/2)) ?_ ?_ ?_
  · intro z hz
    have o := (mem_filter.mp hz).2
    exact ((iff' (z/2)).mp (by rwa [show 2*(z/2)+1=z by omega])).2
  · intro z hz w hw eq
    have a := (mem_filter.mp hz).2
    have b := (mem_filter.mp hw).2
    have aux (i) (hi : i ∈ oddCodes t r) : i/2 ∈ range m := by
      have := (mem_filter.mp hi).2
      exact mem_range.mpr ((iff' (i/2)).mp (by rwa [show 2*(i/2)+1=i by omega])).1
    have e := inj (aux _ hz) (aux _ hw) eq
    omega
  · intro w hw
    have h : w ∈ (range m).image f := full.symm ▸ (mem_filter.mp hw).1
    obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    exact ⟨2*z+1,(iff' z).mpr ⟨mem_range.mp hz,hw⟩,by dsimp only; rw [show (2*z+1)/2=z by omega]⟩

theorem codesLower (t r : ℕ) : t.choose r ≤ (codes t r).card := by
  induction t generalizing r with
  | zero =>
    cases r with
    | zero =>
      rw [Nat.choose_zero_right]
      exact card_pos.mpr ⟨1,by simp [codes,clock,run]⟩
    | succ r => simp
  | succ t ih =>
    have even (r : ℕ) : (codes t r).image (fun i => 2*i) ⊆ codes (t+1) r := by
      intro z hz
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
      have st : step (2*i) = i := by simp [step]
      obtain ⟨l,h,g⟩ := mem_filter.mp hi
      have le := mem_range.mp l
      rw [codes,mem_filter,mem_range,pow_succ' 2 (t+1)]
      exact ⟨by omega,by simp [clock,st,h],by simpa [run,Function.iterate_succ_apply,st] using g⟩
    have card (r : ℕ) : ((codes t r).image (fun i => 2*i)).card = (codes t r).card :=
      card_image_of_injective _ (by intro a b eq;change 2*a=2*b at eq;omega)
    cases r with
    | zero =>
      have := card_le_card (even 0)
      rw [card] at this
      simpa using (ih 0).trans this
    | succ r =>
      have dis : Disjoint (oddCodes t r) ((codes t (r+1)).image (fun i => 2*i)) := by
        rw [disjoint_left]
        intro x hx h
        obtain ⟨z,_,rfl⟩ := mem_image.mp h
        have := (mem_filter.mp hx).2
        omega
      have lb := card_le_card (union_subset (show oddCodes t r ⊆ codes (t+1) (r+1) from
        filter_subset _ _) (even (r+1)))
      rw [card_union_of_disjoint dis,oddCount,card] at lb
      rw [Nat.choose_succ_succ]
      exact (Nat.add_le_add (ih r) (ih (r+1))).trans lb
end
end Q2Audit
#print axioms Q2Audit.codesLower
