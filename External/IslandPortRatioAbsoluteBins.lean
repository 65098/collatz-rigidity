-- Lean 4.30.0-rc2. Binary split per arm plus one pivot index.
import IslandPortRatioAbsolute
namespace IslandPortRatioAbsoluteBins
open ForestPoolPairs GuardLinkJumpBox GuardLinkPoolPhase IslandPortRatioPoolWord
open IslandPortRatioPalette ForestGateFamily IslandPortRatioAbsolute Finset Classical
noncomputable section
variable {n : ℕ} {P : Pair n}
def loss (n : ℕ) := (n+2)^6-(n+1)^6+4
def D (P : Pair n) (i : Arm n) := a P i.1 i.2*2^cut n
theorem wide (a0 : 2^128≤n) (p : real P) (i : Arm n) :
    2*m P i.1 i.2 ≤ 2^loss n*D P i := by
  have d : 2^height n*m P i.1 i.2≤8*(a P i.1 i.2*2^((row P).h i.1)) :=
    by exact_mod_cast (IslandPortRatioPeak.scales a0 p i).1
  have ok : GuardDualTable.Ok (row P) := (p.1.2.2.2.2.2.2.1 P.v p.2.2).2.2.1.1
  have s := (ok.2 i.1).1.2
  have g := Nat.pow_le_pow_right (by decide : 0<2)
    (show (row P).h i.1+4≤loss n+cut n+height n by unfold cut loss; omega)
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos (height n))
  unfold D
  rw [pow_add,pow_add,pow_add] at g
  linarith only [d,Nat.mul_le_mul_left (a P i.1 i.2) g]
theorem bin {d x y : ℕ} (p : 0<d) (h : 2*x/d=2*y/d) :
    2*|(x:ℤ)-y|<d := by
  have b := Nat.mod_add_div (2*x) d
  rw [h] at b
  have := Nat.mod_add_div (2*y) d
  have := Nat.mod_lt (2*x) p
  have := Nat.mod_lt (2*y) p
  rw [show (2:ℤ)=|2| by decide,←abs_mul,abs_lt]
  omega
def cost (n : ℕ) := loss n+(n+1)*2
theorem thin (a0 : 2^128≤n) (p : real P) (i : Arm n)
    {W : Finset ℕ} (r : ℕ → ℕ) (s : ∀ x∈W,r x∈rows P)
    {K : ℕ} (h : 2^cost n*K<W.card) :
    ∃ U⊆W,K<U.card ∧ ∀ x∈U,∀ y∈U,∀ j : Arm n,
      |val P i j (r x)-val P i j (r y)|<GuardLinkQuietDen.den P i j := by
  let f := fun j : Arm n => fun x => rem0 P j.1 j.2 (r x)
  have posD : 0<D P i := Nat.mul_pos (IslandPortRatioPeak.positive P i) (Nat.two_pow_pos _)
  have e (j : Arm n) (x) : f j x<m P j.1 j.2 := Nat.mod_lt _ (pos ..)
  let tag (x : ℕ) : Fin (2^loss n) × (Arm n → Fin 2) :=
    (⟨2*f i x/D P i,(Nat.div_lt_iff_lt_mul posD).mpr
      ((Nat.mul_lt_mul_of_pos_left (e i x) (by decide : 0<2)).trans_le (wide a0 p i))⟩,
    fun j => ⟨2*f j x/m P j.1 j.2,(Nat.div_lt_iff_lt_mul (pos ..)).mpr
      (Nat.mul_lt_mul_of_pos_left (e j x) (by decide : 0<2))⟩)
  have ex : ∃ c,K<(W.filter fun x => tag x=c).card := by
    by_contra! q
    apply h.not_ge
    calc
      _ ≤ (univ.biUnion fun c => W.filter fun x => tag x=c).card :=
        card_le_card (fun x H => mem_biUnion.mpr ⟨tag x,mem_univ _,mem_filter.mpr ⟨H,rfl⟩⟩)
      _ ≤ _ := card_biUnion_le.trans ((sum_le_sum (fun c _ => q c)).trans
        (by simp [cost,pow_add,Arm,IslandPortRatioRelay.Col]))
  obtain ⟨c,H⟩ := ex
  refine ⟨_,filter_subset _ W,H,?_⟩
  intro x X y Y j
  have t := (mem_filter.mp X).2.trans (mem_filter.mp Y).2.symm
  have g := bin (x:=f i x) (y:=f i y) posD (congrArg (fun z => z.1.val) t)
  unfold D at g
  push_cast at g
  exact test a0 p (s x (mem_filter.mp X).1) (s y (mem_filter.mp Y).1) i j g
    (bin (x:=f j x) (y:=f j y) (pos ..) (congrArg (fun z => (z.2 j).val) t))
#print axioms thin
end
end IslandPortRatioAbsoluteBins
