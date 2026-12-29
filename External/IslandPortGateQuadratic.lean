-- Lean 4.30.0-rc2. Ordinary comparison with distinct lower labels and arbitrary source shells.
import IslandPortGateFibres
namespace IslandPortGateQuadratic
open ForestGateFamily IslandPortGateNormal IslandPortGateDest IslandPortGateOrdinary
open IslandPortGateSecond IslandPortGateFibres StripGateClock FloorVisits Filter Finset Classical
open GateTest CrossScale Clock24
noncomputable section
theorem volume : ∃ C : ℕ, 0<C ∧ ∀ᶠ n in atTop,
    2^lower n ≤ C*(height n+1)^2*(labels n).card := by
  obtain ⟨c,p,s⟩ := dense
  refine ⟨144*c,by omega,?_⟩
  filter_upwards [s,IslandPortGateFibres.size,eventually_ge_atTop 20] with n u v a
  have q := shape a
  have e : 2^gap (height n) ≤ 12*(height n+1) := by
    have := Nat.log2_self_le (by omega : 6*height n≠0)
    rw [gap,pow_succ];omega
  have r : 2^(height n-width n) ≤ 2^(height n-lower n)*(12*(height n+1)) := by
    apply le_trans _ (Nat.mul_le_mul_left _ e)
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by unfold width lower;omega)
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos (height n-lower n))
  rw [← pow_add,Nat.sub_add_cancel (by unfold lower;omega : lower n≤height n)]
  apply u.trans
  apply (Nat.mul_le_mul_left c v).trans
  calc
    _ ≤ c*((labels n).card*((6*(height n+1))*2)*
        (2^(height n-lower n)*(12*(height n+1)))) := by gcongr;omega
    _ = _ := by ring

theorem comparison : ∃ C : ℕ, 0<C ∧ ∀ᶠ n in atTop, ∃ S : Finset ℕ,
    2^lower n ≤ C*(height n+1)^2*S.card ∧ Set.InjOn (dest n) (S : Set ℕ) ∧
    (∀ z∈S, ready n z ∧ run z (extra n)<2^upper n ∧
      (∃ t≤6*height n, Landing (2^lower n) z (dest n z) t) ∧
      ∀ j>height n, ∃ x m, 2^j≤x ∧ x<2^(j+1) ∧ Converges x ∧ 0<m ∧ m≤j+1 ∧
        Landing (2^height n) x z m ∧ odds x m=0) ∧
    ∀ z∈S, ∀ v∈S, z≠v → ∀ x y m t, Landing (2^height n) x z m →
      Landing (2^height n) y v t → ∀ i≤m+extra n, ∀ k≤t+extra n, run x i≠run y k := by
  obtain ⟨C,c,g⟩ := volume
  refine ⟨C,c,?_⟩
  filter_upwards [g,lands,eventually_ge_atTop 20] with n h l a
  have p : ∀ w∈labels n, ∃ z∈clean n, dest n z=w := fun _ m => mem_image.mp m
  choose! f u e using p
  let S := (labels n).image f
  have b : ∀ z∈S, z∈ordinary n ∧ ready n z ∧
      ∃ t≤6*height n, Landing (2^lower n) z (dest n z) t := by
    intro z t
    obtain ⟨w,m,rfl⟩ := mem_image.mp t
    obtain ⟨r,_,_,k⟩ := l _ (u w m)
    exact ⟨r,(ok r).2,k⟩
  have inj : Set.InjOn (dest n) (S : Set ℕ) := by
    intro z h v g r
    obtain ⟨w,m,rfl⟩ := mem_image.mp h
    obtain ⟨y,t,rfl⟩ := mem_image.mp g
    rw [e w m,e y t] at r
    exact congrArg f r
  refine ⟨S,?_,inj,?_,?_⟩
  · have sub : labels n ⊆ S.image (dest n) :=
      fun w m => mem_image.mpr ⟨f w,mem_image_of_mem _ m,e w m⟩
    exact h.trans (Nat.mul_le_mul_left _ ((card_le_card sub).trans card_image_le))
  · intro z t
    obtain ⟨r,q,m⟩ := b z t
    exact ⟨q,short a q.1 (ok r).1,m,fun _ j => IslandPortGateLift.lift r j⟩
  intro z hz v hv ne x y m t s r i hi k hk
  exact IslandPortGateDense.cross a s r (b z hz).2.1 (b v hv).2.1
    (fun e => ne (inj hz hv e)) hi hk
#print axioms volume
#print axioms comparison
end
end IslandPortGateQuadratic
