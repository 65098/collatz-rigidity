-- Lean 4.30.0-rc2. Adaptive binary choices on either arm of actual descendants.
import IslandPortDeadline
namespace IslandPortFresh
open IslandPortDeadline IslandPortFamilyCost CrossScale Clock24 Classical
noncomputable section
variable {H w Q d h x r j : ℕ} {A : Finset ℕ}

theorem family (p : Group H w Q d h x r j A) : IslandPortGrove.Family w Q 0 h x r j A := by
  refine ⟨p.1,p.2.2.1,?_⟩
  intro y t
  obtain ⟨m,q⟩ := p.2.2.2 y t
  exact ⟨(inside m).2,q⟩

theorem digit {y z i : ℕ} (a : y%2^i=z%2^i) (u : run y i%2=run z i%2) :
    y%2^(i+1)=z%2^(i+1) := by
  have e (Y : ℕ) : run Y i%2=(run (Y%2^i) i%2+Y/2^i%2)%2 := by
    have m := (DeepFork.shadow (Y%2^i) (Y/2^i) i).2
    rw [Nat.mod_add_div] at m
    have v : 3^odds (Y%2^i) i%2=1 := by rw [Nat.pow_mod];simp
    rw [m,Nat.add_mod,Nat.mul_mod,v,one_mul,Nat.mod_mod]
  rw [e y,e z,a] at u
  rw [pow_succ,Nat.mod_mul,Nat.mod_mul (x:=z),a,show y/2^i%2=z/2^i%2 by omega]

theorem charge {α : Type*} (p : Group H w Q d h x r j A)
    (F : ℕ → Finset ℕ) (f : ℕ → α) (Y : Finset α) (a : ∀ y∈A, f y∈Y)
    (b : Fresh h w j A F)
    (u : ∀ y∈A, ∀ i∈F y, ∀ z∈A, f y=f z → y%2^i=z%2^i →
      ∃ side : ℕ, run (y+side) i%2=run (z+side) i%2)
    (B : ℕ) (t : ∀ y∈A, B≤(F y).card) :
    2^B < Y.card*(j-(h+w)+1)^2 := by
  apply price (family p) F f Y a b _ B t
  intro y m i l z q e v
  obtain ⟨s,c⟩ := u y m i l z q e v
  exact Nat.ModEq.add_right_cancel' s (digit (Nat.ModEq.add_right s v) c)

def trace (h w j y : ℕ) (side : ℕ → ℕ → ℕ) (i : ℕ) :=
  if i∈Finset.Ico (h+1+w) (j+1) then run (y+side i (y%2^i)) i%2 else 0

theorem volume (p : Group H w Q d h x r j A) (side : ℕ → ℕ → ℕ) :
    2^(j-(h+w)) < (A.image (fun y => trace h w j y side)).card*(j-(h+w)+1)^2 := by
  apply charge p (fun _ => Finset.Ico (h+1+w) (j+1)) (fun y => trace h w j y side) _
    (fun _ t => Finset.mem_image_of_mem _ t) (fun _ _ => Finset.Subset.refl _) _
  · intro y _
    rw [Nat.card_Ico];omega
  intro y _ i m z _ e a
  have v := congrFun e i
  simp only [trace,if_pos m,a] at v
  exact ⟨_,v⟩
#print axioms charge
#print axioms volume
end
end IslandPortFresh
