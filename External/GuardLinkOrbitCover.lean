-- Lean 4.30.0-rc2. Different residual times share a single family of binary windows.
import GuardLinkOrbitTail
namespace GuardLinkOrbitCover
open ForestGateFamily StripPoolAfter StripPreSpan GuardLinkOrbitTail Finset
variable {n k x y z v d t A Q : ℕ}
def label (A x d : ℕ) := 2^A*x/2^d
def block (A x d : ℕ) := label A x d % 2^A

theorem interval (L : Tail n k x z d) (A : ℕ) :
    3^k*label A x d ≤ 2^A*z ∧ 2^A*z ≤ 3^k*(label A x d+1)+2^A*k := by
  obtain ⟨l,u⟩ := GuardPackSpace.line L.1 L.2
  have b : 2^d*label A x d≤2^A*x := Nat.mul_div_le _ _
  have c : 2^A*x<2^d*(label A x d+1) := Nat.lt_mul_div_succ _ (Nat.two_pow_pos _)
  constructor
  · apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos d)
    linarith only [Nat.mul_le_mul_left (3^k) b,Nat.mul_le_mul_left (2^A) l]
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos d)
  linarith only [Nat.mul_le_mul_left (3^k) c.le,Nat.mul_le_mul_left (2^A) u]

theorem separate (L : Tail n k x z d) (R : Tail n k y v t)
    (h : Strong n z v) (a : 3^k+2^A*k≤2^A*(tol n-1)) :
    label A x d≠label A y t := by
  intro e
  obtain ⟨l,u⟩ := interval L A
  obtain ⟨b,c⟩ := interval R A
  rw [e] at l u
  apply h.1
  constructor <;> apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos A) <;>
    linarith only [l,u,b,c,a]

theorem bound (L : Tail n k x z d) (p : 2^height n<3^k*Q) :
    label A x d/2^A<Q := by
  apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos A)).mpr
  apply Nat.lt_of_mul_lt_mul_left (a:=3^k)
  apply (interval L A).1.trans_lt
  rw [mul_comm Q, mul_left_comm]
  exact Nat.mul_lt_mul_of_pos_left (L.1.2.1.trans_lt p) (Nat.two_pow_pos _)

theorem cover {W : Finset ℕ} {X D Z : ℕ → ℕ} (L : ∀ i∈W,Tail n k (X i) (Z i) (D i))
    (h : ∀ i∈W,∀ j∈W,i≠j → Strong n (Z i) (Z j))
    (a : 3^k+2^A*k≤2^A*(tol n-1)) (p : 2^height n<3^k*Q) :
    W.card ≤ (W.image (fun i => block A (X i) (D i))).card*Q := by
  let f := fun i => label A (X i) (D i)
  let B := fun i => block A (X i) (D i)
  let F := fun i => (B i,f i/2^A)
  have inj : Set.InjOn F W := by
    intro i I j J e
    have s : f i%2^A=f j%2^A := congrArg Prod.fst e
    have q : f i/2^A=f j/2^A := congrArg Prod.snd e
    have w := Nat.mod_add_div (f i) (2^A)
    rw [s,q,Nat.mod_add_div] at w
    by_contra ne
    exact separate (L i I) (L j J) (h i I j J ne) a w.symm
  have sub : W.image F ⊆ (W.image B) ×ˢ range Q := by
    intro v V
    obtain ⟨i,I,rfl⟩ := mem_image.mp V
    exact mem_product.mpr ⟨mem_image_of_mem _ I,mem_range.mpr (bound (A:=A) (L i I) p)⟩
  simpa [card_image_of_injOn inj, B] using card_le_card sub
#print axioms cover
end GuardLinkOrbitCover
