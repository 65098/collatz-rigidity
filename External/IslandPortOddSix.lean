-- Lean 4.30.0-rc2. Next odd target, partition exponents into six consecutive values.
import IslandPortOddTags
namespace IslandPortOddSix
open IslandPortOddTags IslandPortRealMenu GuardPeelClock CrossScale Clock24 Finset Classical
noncomputable section

theorem unitAfter {x t : ℕ} (p : ∃ i<t, run x i%2=1) : run x t%3≠0 := by
  induction t with
  | zero => simp at p
  | succ t ih =>
    obtain ⟨i,l,m⟩ := p
    rw [run,T]
    split
    · have ne : i≠t := by intro he;subst i;omega
      have := ih ⟨i,by omega,m⟩
      omega
    omega

theorem previous {L r x t i e : ℕ} (p : Tag L r x t) (l : i<t)
    (m : run x i%2=1) (b : 3*run x i+1=2^e*run x t) : 2≤e ∧ run x t%3≠0 := by
  refine ⟨?_,unitAfter ⟨i,l,m⟩⟩
  have a := p.2.1 i l m
  rw [b] at a
  by_contra! h
  have k : 2^e ≤ 2^1 := Nat.pow_le_pow_right (by decide) (by omega)
  exact p.2.2.2.not_ge (a.trans (Nat.mul_le_mul_left _
    ((Nat.mul_le_mul_right _ k).trans (by omega))))

def slots (z : ℕ) := (range 6).filter fun e =>
  (2^e*z)%9=4 ∨ (2^e*z)%9=7
theorem small (z : ℕ) (p : z<9) : (slots z).card≤2 := by
  have a : ∀ i : Fin 9, (slots i.val).card≤2 := by decide
  exact a ⟨z,p⟩
def codes (w b : ℕ) := (range b).sigma fun j => slots ((2^(6*j)*w)%9)
theorem size (w b : ℕ) : (codes w b).card≤b*2 := by
  unfold codes
  rw [card_sigma]
  exact (sum_le_card_nsmul _ _ 2 (fun _ _ => small _ (by omega))).trans_eq
    (by rw [smul_eq_mul,card_range])
theorem enc {w b v e : ℕ} (u : v%3≠0) (l : e<6*b) (a : 3*v+1=2^e*w) :
    (⟨e/6,e%6⟩ : Σ _ : ℕ, ℕ) ∈ codes w b := by
  refine mem_sigma.mpr ⟨mem_range.mpr (by change e/6<b;omega),mem_filter.mpr ⟨mem_range.mpr (by change e%6<6;omega),?_⟩⟩
  dsimp only
  have h : (2^(e%6)*(2^(6*(e/6))*w%9))%9=(3*v+1)%9 := by
    rw [Nat.mul_mod_mod,← mul_assoc,← pow_add,Nat.mod_add_div,a]
  rw [h];omega

theorem compress {I : Finset Idx} {f t e : Idx → ℕ} {L r w b : ℕ}
    (p : ∀ i∈I, Tag L r (f i) (t i))
    (d : ∀ i∈I, ∀ j∈I, i≠j → Disjoint (path L r (f i)) (path L r (f j)))
    (u : ∀ i∈I, ∃ k<t i, run (f i) k%2=1)
    (a : ∀ i∈I, e i<6*b ∧ 3*run (f i) (t i)+1=2^(e i)*w) : I.card≤b*2 := by
  apply le_trans _ (size w b)
  apply card_le_card_of_injOn (fun i => (⟨e i/6,e i%6⟩ : Σ _ : ℕ, ℕ))
  · exact fun i hi => enc (unitAfter (u i hi)) (a i hi).1 (a i hi).2
  intro i hi j hj h
  have h1 : e i/6=e j/6 := congrArg Sigma.fst h
  have h2 : e i%6=e j%6 := congrArg (fun z : Σ _ : ℕ, ℕ => z.2) h
  have s := (a i hi).2
  rw [show e i=e j by omega,← (a j hj).2] at s
  by_contra ne
  exact next (p i hi) (p j hj) (d i hi j hj ne) (congrArg T (by omega))
#print axioms previous
#print axioms compress
end
end IslandPortOddSix
