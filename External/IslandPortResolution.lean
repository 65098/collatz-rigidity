-- Lean 4.30.0-rc2, External/PathBudget and IslandPortLocal.
import PathBudget
import IslandPortLocal
namespace IslandPortResolution
open IslandRestart IslandPortShear IslandPortLocal Classical
noncomputable section
variable {S : Finset ℕ} {H D L m : ℕ} {I J : ℕ → ℕ}

theorem cell (s : S ⊆ Finset.range (2^H))
    (p : ∀ x∈S, First D x (I x) ∧ First D (x+1) (J x) ∧
      max (I x) (J x) ≤ H ∧ L ≤ max (I x) (J x)-min (I x) (J x) ∧ m ≤ min (I x) (J x))
    (a : ∀ x∈S, ∀ y∈S, x%2^m=y%2^m ∧ max (I x) (J x)=max (I y) (J y) ∧
      |skew x D (I x) (J x)-skew y D (I y) (J y)|<1/2^L) :
    S.card*2^(m+L)≤2^H := by
  let F := fun x => Finset.range m ∪ Finset.Ico (max (I x) (J x)-L) (max (I x) (J x))
  have free : ∀ x∈S, F x ⊆ Finset.range H := by
    intro x h i e
    obtain ⟨_,_,w,u,v⟩ := p x h
    apply Finset.mem_range.mpr
    rcases Finset.mem_union.mp e with b|b
    · have := Finset.mem_range.mp b;omega
    exact (Finset.mem_Ico.mp b).2.trans_le w
  rw [← smul_eq_mul,← Finset.sum_const]
  apply le_trans _ (PathBudget.bound s free ?_)
  · apply Finset.sum_le_sum
    intro x h
    obtain ⟨_,_,w,u,v⟩ := p x h
    apply Nat.pow_le_pow_right (by decide)
    unfold F
    rw [Finset.card_union_of_disjoint,Finset.card_range,Nat.card_Ico]
    · omega
    exact Finset.disjoint_left.mpr fun i g f => by
      have := Finset.mem_range.mp g
      have := Finset.mem_Ico.mp f
      omega
  intro x hx i hi y hy e
  obtain ⟨r,g,l⟩ := a x hx y hy
  rcases Finset.mem_union.mp hi with z|z
  · exact Nat.ModEq.of_dvd (pow_dvd_pow 2 (Finset.mem_range.mp z : i+1≤m))
      (show x ≡ y [MOD 2^m] from r)
  obtain ⟨v,w⟩ := Finset.mem_Ico.mp z
  obtain ⟨b,c,_,f,_⟩ := p x hx
  obtain ⟨B,C,_⟩ := p y hy
  have t := lastBits b c B C e (by omega) (by omega) (by omega) l
  exact Nat.ModEq.of_dvd (pow_dvd_pow 2 w) (show x ≡ y [MOD 2^max (I x) (J x)] from t)

theorem cover {α : Type*} (s : S ⊆ Finset.range (2^H))
    (p : ∀ x∈S, First D x (I x) ∧ First D (x+1) (J x) ∧
      max (I x) (J x) ≤ H ∧ L ≤ max (I x) (J x)-min (I x) (J x) ∧ m ≤ min (I x) (J x))
    (r : ℕ) (c : ∀ x∈S, x%2^m=r) (Y : Finset α) (f : ℕ → α) (u : ∀ x∈S, f x∈Y)
    (a : ∀ x∈S, ∀ y∈S, f x=f y → max (I x) (J x)=max (I y) (J y) →
      |skew x D (I x) (J x)-skew y D (I y) (J y)|<1/2^L) :
    S.card*2^(m+L)≤Y.card*(H+1)*2^H := by
  let g x := (f x,max (I x) (J x))
  let A := Y ×ˢ Finset.range (H+1)
  have h : ∀ x∈S, g x∈A := fun x q => Finset.mem_product.mpr
    ⟨u x q,Finset.mem_range.mpr (Nat.lt_succ_of_le (p x q).2.2.1)⟩
  rw [show Y.card*(H+1)=A.card by simp [A],← smul_eq_mul,← Finset.sum_const,
    ← Finset.sum_fiberwise_of_maps_to (g:=g) (t:=A) h (fun _ => (2:ℕ)^(m+L)),← smul_eq_mul]
  apply Finset.sum_le_card_nsmul
  intro z _
  simp only [Finset.sum_const,smul_eq_mul]
  apply cell ((Finset.filter_subset _ _).trans s)
    (fun x q => p x (Finset.mem_filter.mp q).1)
  intro x hx y hy
  obtain ⟨b,d⟩ := Finset.mem_filter.mp hx
  obtain ⟨B,F⟩ := Finset.mem_filter.mp hy
  have t := d.trans F.symm
  exact ⟨(c x b).trans (c y B).symm,congrArg Prod.snd t,
    a x b y B (congrArg Prod.fst t) (congrArg Prod.snd t)⟩
#print axioms cover
end
end IslandPortResolution
