import FuseLocal
namespace FuseBlocks
open Finset Classical FuseFamily FuseShift FuseTime GateTest FuseLocal
noncomputable section

def coeff (d q : ℕ) := 1028*d*q

theorem necessary (bad : ∃ x, 0 < x ∧ ¬Converges x) :
    ∃ d L : ℕ, 0 < d ∧ ∀ q R N : ℕ, 0 < q → L ≤ R → scale (coeff d q) R ≤ N →
      ∀ A, inBox A R → A.Nonempty → N ≤ 2*d*(sparse A q N N).card := by
  obtain ⟨T,u⟩ := ready
  obtain ⟨d,L,e⟩ := BoundaryDensity.both bad
  have p : 0 < d := by
    have z := (e (L+1) (by omega)).2
    by_contra! a
    rw [show d=0 by omega,zero_mul] at z
    omega
  obtain ⟨w,r⟩ := exists_nat_gt (FuseWarm.K T+51)
  refine ⟨d,L+w,p,?_⟩
  intro q R N j v a A f b
  have g : R ≤ N := by
    apply le_trans _ a
    unfold scale
    have y : R ≤ (coeff d q*coeff d q+50)*(R*R) := by
      have z : R ≤ R*R := by nlinarith
      exact z.trans (Nat.le_mul_of_pos_left _ (by omega))
    exact y.trans Nat.lt_two_pow_self.le
  have z : N ≤ d*(rootSet N N).card := by rw [tally];exact (e N (by omega)).2
  have c : 0 < coeff d q := by unfold coeff;positivity
  have t := upper u c (r.le.trans (by exact_mod_cast (show w ≤ R by omega))) a f b q N
  unfold coeff at t
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 514*q by positivity)
  linarith only [t,Nat.mul_le_mul_left (1028*q) z]

def test (A : Tags) (q y : ℕ) (J : ℕ → ℕ × ℕ → ℕ) :=
  q*(A.filter fun i => HeightGain.Safe (J y i) (FuseFamily.map i y)).card < A.card
def uncertified (A : Tags) (q x N : ℕ) (J : ℕ → ℕ × ℕ → ℕ) :=
  (range N).filter fun j => test A q (x+j) J

theorem inclusion (A : Tags) (q x N : ℕ) (J : ℕ → ℕ × ℕ → ℕ) :
    sparse A q x N ⊆ uncertified A q x N J := by
  intro i a
  obtain ⟨b,v⟩ := mem_filter.mp a
  refine mem_filter.mpr ⟨b,lt_of_le_of_lt (Nat.mul_le_mul_left _ (card_le_card ?_)) v⟩
  intro j h
  obtain ⟨e,t,g,_⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨e,⟨t,g⟩⟩

def Bound := ∀ d L : ℕ, 0 < d → ∃ q R N : ℕ, 0 < q ∧ L ≤ R ∧
  scale (coeff d q) R ≤ N ∧ ∃ A, inBox A R ∧ A.Nonempty ∧
    ∃ J, 2*d*(uncertified A q N N J).card < N

theorem sufficient (p : Bound) : ∀ x, 0 < x → Converges x := by
  intro x l
  by_contra h
  obtain ⟨d,L,f,g⟩ := necessary ⟨x,l,h⟩
  obtain ⟨q,R,N,j,v,a,A,t,b,J,e⟩ := p d L f
  exact e.not_ge ((g q R N j v a A t b).trans (Nat.mul_le_mul_left _ (card_le_card (inclusion ..))))

def interval (R : ℕ) : Tags := (range 1) ×ˢ (range (2^(R*R)))

theorem valid (R : ℕ) : inBox (interval R) R ∧ (interval R).Nonempty := by
  refine ⟨?_,⟨(0,0),mem_product.mpr ⟨mem_range.mpr (by decide),mem_range.mpr (Nat.two_pow_pos _)⟩⟩⟩
  intro i I
  obtain ⟨a,b⟩ := mem_product.mp I
  exact ⟨Nat.le_of_lt_succ (mem_range.mp a) |>.trans (Nat.zero_le R),(mem_range.mp b).le⟩

theorem many (bad : ∃ x, 0 < x ∧ ¬Converges x) :
    ∃ d L : ℕ, 0 < d ∧ ∀ q R : ℕ, 0 < q → L ≤ R →
      let N := scale (coeff d q) R
      N ≤ 2*d*((range N).filter fun i =>
        q*((range (2^(R*R))).filter fun c => Converges (N+i+c)).card < 2^(R*R)).card := by
  obtain ⟨d,L,p,g⟩ := necessary bad
  refine ⟨d,L,p,?_⟩
  intro q R a b N
  have j := g q R N a b le_rfl _ (valid R).1 (valid R).2
  apply j.trans
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro i I
  obtain ⟨v,w⟩ := mem_filter.mp I
  have z : (interval R).card = 2^(R*R) := by simp [interval]
  unfold poor at w
  rw [z] at w
  refine mem_filter.mpr ⟨v,lt_of_le_of_lt (Nat.mul_le_mul_left _ ?_) w⟩
  unfold good
  apply card_le_card_of_injOn (fun c => (0,c))
  · intro c h
    obtain ⟨l,e⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (show 0 < 1 by decide),l⟩,by simpa [FuseFamily.map] using e⟩
  exact fun _ _ _ _ e => congrArg Prod.snd e
#print axioms many
end
end FuseBlocks
