-- Lean 4.30.0-rc2. A single common clock and pairwise Shield with .993B distinct suffix digits.
import GuardLinkDigitPack
namespace GuardLinkDigitFamily
open ForestGateFamily StripNearTest ForestTernaryCut GuardLinkOrbitTail GuardLinkOrbitCover
open GuardLinkDigitPack StripPoolShield Finset Classical
noncomputable section
variable {n k : ℕ}
theorem pick (a : 2^128≤n) (b : k≤height n) (T : ℕ → ℕ)
    (h : ∀ i<N n,T i≤6*k) :
    ∃ d,2^(993*height n/1000)<((range (N n)).filter (fun i => T i=d)).card := by
  have r := (StripPoolRates.room a).1
  have u : 6*k+1<2^(height n/1000-1) := by
    have q : 2^20*(height n/1000-21+1)≤2^(height n/1000-1) := by
      apply (Nat.mul_le_mul_left _ (Nat.lt_two_pow_self (n:=height n/1000-21))).trans
      rw [←pow_add,show 20+(height n/1000-21)=height n/1000-1 by omega]
    omega
  have v : (6*k+1)*2^(993*height n/1000)<N n := by
    apply (Nat.mul_lt_mul_of_pos_right u (Nat.two_pow_pos _)).trans_le
    rw [←pow_add,N]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have m : ∀ i∈range (N n),T i∈range (6*k+1) :=
    fun i I => mem_range.mpr (Nat.lt_succ_of_le (h i (mem_range.mp I)))
  have E : ∑ d∈range (6*k+1),((range (N n)).filter (fun i => T i=d)).card=N n := by
    simpa using (Finset.sum_fiberwise_of_maps_to (g:=T) (t:=range (6*k+1)) m (fun _ => (1:ℕ)))
  by_contra! q
  apply v.not_ge
  conv_lhs => rw [←E]
  simpa using (sum_le_sum (s:=range (6*k+1)) (fun d _ => q d))

def Example (n k : ℕ) :=
  ∃ (S : Finset ℕ) (X Z : ℕ → ℕ) (d : ℕ), 3*k≤d ∧ d≤6*k ∧ bits n≤d ∧
    (∀ i∈S,Z i∈shell n ∧ Z i%3≠0 ∧ X i%3≠0 ∧ X i%2=1 ∧ Tail n k (X i) (Z i) d ∧
      X i/2^(d-bits n)<2^bits n) ∧
    (∀ i∈S,∀ j∈S,i≠j → Shield n (Z i) (Z j)) ∧
    2^(993*height n/1000)<(S.image (fun i => X i/2^(d-bits n))).card

theorem control (a : 2^128≤n) (b : k≤height n) (p : 2^height n<3^k)
    (r : 3^k+2^bits n*k≤2^bits n*(StripPreSpan.tol n-1)) : Example n k := by
  obtain ⟨Z,z,f⟩ := pack a
  have u : 0 < k := by
    by_contra! h
    rw [show k=0 by omega,pow_zero] at p
    exact p.not_ge (Nat.two_pow_pos _)
  have A := (GuardLinkDigitControl.room a b).2.2
  have ex (i) (I : i<N n) :
      ∃ x d, Tail n k x (Z i) d ∧ x%3≠0 ∧ x%2=1 ∧ 3*k≤d ∧ d≤6*k := by
    obtain ⟨l,h⟩ := mem_Ioc.mp (z i I).1
    have H := (StripPoolRates.room a).1
    have g : 2^height n<2*Z i := by
      rw [show height n=height n-1+1 by omega,pow_succ];omega
    obtain ⟨x,d,L,o,t,v,c,e,_⟩ := GuardLinkDigitLift.lift (z i I).2 g h k
    exact ⟨x,d,⟨L,o⟩,t,v u,c,e⟩
  choose! X D L m o c e using ex
  obtain ⟨d,w⟩ := pick a b D e
  let S := (range (N n)).filter (fun i => D i=d)
  have h (i) (I : i∈S) : i<N n ∧ D i=d := by simpa [S] using I
  have t (i) (I : i∈S) : Tail n k (X i) (Z i) d := by rw [←(h i I).2];exact L i (h i I).1
  obtain ⟨i,I⟩ := card_pos.mp ((Nat.two_pow_pos _).trans w)
  have q := h i I
  have y := c i q.1
  have v := e i q.1
  have J := q.2
  refine ⟨S,X,Z,d,by omega,by omega,(ForestTailBlock.read (t i I) p A).1,?_,?_,?_⟩
  · intro j j0
    have s := (h j j0).1
    exact ⟨(z j s).1,(z j s).2,m j s,o j s,t j j0,(ForestTailBlock.read (t j j0) p A).2.2⟩
  · exact fun j J l V ne => f j (h j J).1 l (h l V).1 ne
  apply w.trans_eq
  symm
  apply card_image_of_injOn
  intro j j0 l l0 eq
  by_contra ne
  apply separate (t j j0) (t l l0) (f j (h j j0).1 l (h l l0).1 ne).1 r
  rw [(ForestTailBlock.read (t j j0) p A).2.1,(ForestTailBlock.read (t l l0) p A).2.1]
  exact eq
theorem many (a : 2^128≤n) :
    ∃ k≤height n,2^height n<3^k ∧ 3^k≤3*2^height n ∧ Example n k := by
  obtain ⟨k,b,p,q,r⟩ := ForestTernaryCut.cut a
  exact ⟨k,b,p,q,control a b p r⟩
#print axioms many
end
end GuardLinkDigitFamily
