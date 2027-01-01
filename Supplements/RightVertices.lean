import StripGateFixed
namespace RightVertices
open StripGateCore StripGateFixed StripGateBridge StripGateDual StripGatePixel
open ForestGateFamily ForestGateUniversal GateTest Finset Filter Classical

theorem times {j n x z v} {d : Data} (a : 5000≤n) (u : InBlock j n) (b : x∈both j)
    (p : fixed n x z v d) : d.1.1 ≤ 6*j ∧ d.2.1 ≤ 6*j := by
  obtain ⟨_,_,i,m,_,_,r,s,k,l,_⟩ := pair b (tune a u).1
  rw [ForestGatePaths.time p.1 r,ForestGatePaths.time p.2.1 s]
  exact ⟨k,l⟩

theorem bothTimes {n h k c e} (a : 5000≤n) (p : InBlock h n) (q : InBlock k n)
    (u : realPair n h k c e) :
    (c.1.1.1.1 ≤ 6*h ∧ c.1.1.2.1 ≤ 6*h) ∧ (c.1.2.1.1 ≤ 6*k ∧ c.1.2.2.1 ≤ 6*k) := by
  obtain ⟨_,_,_,b,g,r,s,_⟩ := u
  exact ⟨times a p b r,times a q g s⟩

theorem many {D : ℕ} {S : Edges} (s : stable D S) (u : S.Nonempty) :
    D < (S.image Prod.fst).card ∧ D < (S.image Prod.snd).card := by
  obtain ⟨p,h⟩ := u
  constructor
  · apply (s p h).2.trans_le
    apply card_le_card_of_injOn Prod.fst
    · exact fun _ a => mem_image_of_mem _ (mem_filter.mp a).1
    intro x b y c l
    exact Prod.ext l ((mem_filter.mp b).2.trans (mem_filter.mp c).2.symm)
  · apply (s p h).1.trans_le
    apply card_le_card_of_injOn Prod.snd
    · exact fun _ a => mem_image_of_mem _ (mem_filter.mp a).1
    intro x b y c l
    exact Prod.ext ((mem_filter.mp b).2.trans (mem_filter.mp c).2.symm) l

theorem forced (bad : ∃ x, 0<x ∧ ¬Converges x) :
    ∃ᶠ n in atTop, ∃ h k, InBlock h n ∧ InBlock k n ∧ n≤h-k ∧
    ∃ c∈colors h, ∃ i, ∃ S : Edges, S.Nonempty ∧ stable (2^(h-k-n/2)) S ∧
      2^((n+1)/2)<(S.image Prod.fst).card ∧ 2^((n+1)/2)<(S.image Prod.snd).card ∧
      (c.1.1.1.1 ≤ 6*h ∧ c.1.1.2.1 ≤ 6*h) ∧ (c.1.2.1.1 ≤ 6*k ∧ c.1.2.2.1 ≤ 6*k) ∧
      ∀ e∈S, realPair n h k c e ∧ topWord n h k c e.1=i ∧ lowWord n h k c e.2=i := by
  apply ((StripGateFixed.forced bad).and_eventually (eventually_ge_atTop 5000)).mono
  rintro n ⟨⟨h,k,p,q,r,c,d,i,S,u,v,f⟩,a⟩
  have t := many v u
  have b := Nat.pow_le_pow_right (by decide : 0<2) (by omega : (n+1)/2≤h-k-n/2)
  obtain ⟨e,l⟩ := u
  have g := bothTimes a p q (f e l).1
  exact ⟨h,k,p,q,r,c,d,i,S,⟨e,l⟩,v,b.trans_lt t.1,b.trans_lt t.2,g.1,g.2,f⟩

#print axioms times
#print axioms bothTimes
#print axioms many
#print axioms forced
end RightVertices
