-- Lean 4.30.0-rc2. Through-rectangle forces distinct actual late suffixes.
import IslandPortRatioFour
namespace IslandPortRatioWords
open IslandPortRatioFour IslandPortRatioRect GuardDualTable GuardLinkRect ForestGateFamily
open StripTriGraph StripTriStamp StripRectThrough Finset Classical
noncomputable section
variable {n : ℕ} {F : Data n} {j r k : Fin (n+1)} {L R : Finset ℕ}
def side (D : Data n) (J K : Fin (n+1)) :=
  X D J/2^stop n (D.h K)%2

theorem decode {D E : Data n} {J M K j' r' k' : Fin (n+1)}
    (a : 5000≤n) (b : F.h k<F.h j)
    (d : Witness F j r k L R D J M K) (g : Witness F j r k L R E j' r' k')
    (z : D.z J=E.z j') {u : ℕ} (l : u≤cut n)
    (s : word D J u=word E j' u) (t : side D J K=side E j' k') :
    D.v K=E.v k' := by
  obtain ⟨p,h,_,e,q,_⟩ := d
  obtain ⟨v,h',_,e',q',_⟩ := g
  have i := congrArg (fun c : Code => c.1.1) (q.trans q'.symm)
  have m := congrArg (fun c : Code => c.1.2.2) (q.trans q'.symm)
  have x := IslandPortRatioFour.close a p v (h.trans h'.symm) i z l s K
  have y := IslandPortRatioFour.close a v p (h'.trans h.symm) i.symm z.symm l s.symm k'
  apply IslandPortRatioFour.right (k:=K) (K:=k') (j:=J) (J:=j') a p v (by omega) (by omega) (e.trans e'.symm) m
  unfold side at t
  rw [e,e'] at t
  rw [e] at x ⊢
  rw [e'] at y
  let B := 2^stop n (F.h k)
  have f : 2^(stop n (F.h k)-gain n)≤B := Nat.pow_le_pow_right (by decide) (Nat.sub_le ..)
  have c : X E j'/B≤X D J/B+1 := by
    apply (Nat.div_le_div_right (show X E j'≤X D J+B by omega)).trans
    rw [Nat.add_div_right _ (by unfold B;positivity)]
  have d0 : X D J/B≤X E j'/B+1 := by
    apply (Nat.div_le_div_right (show X D J≤X E j'+B by omega)).trans
    rw [Nat.add_div_right _ (by unfold B;positivity)]
  unfold B at *
  omega

def has (F : Data n) (j r k : Fin (n+1)) (L R : Finset ℕ) (z u v y : ℕ) :=
  ∃ (D : Data n) (J M K : Fin (n+1)), Witness F j r k L R D J M K ∧
    D.z J=z ∧ D.v K=v ∧ word D J u=y

theorem cap (a : 5000≤n) (b : F.h k<F.h j) {u : ℕ} (l : u≤cut n)
    {z : ℕ} {A : Finset ℕ} {f : ℕ → ℕ}
    (p : ∀ v∈A, has F j r k L R z u v (f v)) :
    A.card≤(A.image f).card*2 := by
  haveI : Nonempty (Data n) := ⟨F⟩
  unfold has at p
  choose! D J M K g using p
  rw [← card_range 2,← card_product]
  apply card_le_card_of_injOn (fun v => (f v,side (D v) (J v) (K v)))
  · exact fun v e => mem_product.mpr ⟨mem_image_of_mem f e,mem_range.mpr (Nat.mod_lt _ (by decide))⟩
  intro i e o h eq
  obtain ⟨d,t,w,q⟩ := g i e
  obtain ⟨d',t',w',q'⟩ := g o h
  exact w.symm.trans ((decode a b d d' (t.trans t'.symm) l
    (q.trans ((congrArg Prod.fst eq).trans q'.symm)) (congrArg Prod.snd eq)).trans w')

theorem many (a : 5000≤n) (b : F.h k<F.h j) (w : Box F j r k L R)
    {z : ℕ} (x : z∈L) {u : ℕ} (l : u≤cut n) :
    ∃ f : ℕ → ℕ, (∀ v∈R, has F j r k L R z u v (f v)) ∧
      2^(F.h r-F.h k-n/4)≤(R.image f).card*2 := by
  have p : ∀ v∈R, ∃ y, has F j r k L R z u v y := by
    intro v t
    obtain ⟨_,D,_,i,_,J,M,K,g,r0,k0,_⟩ := GuardLinkRect.extend w x t
    exact ⟨_,D i,J,M,K,g,r0,k0,rfl⟩
  choose! f g using p
  exact ⟨f,g,w.2.2.2.1.trans (cap a b l g)⟩
#print axioms cap
#print axioms many
end
end IslandPortRatioWords
