-- Lean 4.30.0-rc2. Concentration and pair count inside one true descendant family.
import IslandPortBox
namespace IslandPortPairs
open IslandPortDeadline IslandPortMulti IslandPortBox IslandRestart Classical
noncomputable section
variable {A : Finset ℕ} {H w Q d h x r j L n B : ℕ} {I J : ℕ → ℕ → ℕ} {D : ℕ → ℕ}
def costs (k L n : ℕ) := (k-n*(L-1)).choose n

def Test (A : Finset ℕ) (m H L n B : ℕ) (D : ℕ → ℕ) (I J : ℕ → ℕ → ℕ) :=
  (∀ y∈A, ∀ t<n, First (D t) y (I y t) ∧ First (D t) (y+1) (J y t) ∧
    top I J y t≤H ∧ m+L≤top I J y t) ∧
  (∀ y∈A, ∀ i<n, ∀ t<n, i<t → top I J y i+L≤top I J y t) ∧
  (∀ y∈A, B≤(good I J L y n).card)

theorem box (p : Group H w Q d h x r j A) (l : 0<L)
    (g : Test A (h+1+w) (j+1) L n B D I J) {S : Finset ℕ} (s : S⊆A)
    (a : ∀ y∈S, ∀ z∈S, ∀ i<n, top I J y i=top I J z i →
      usable I J L y i → |val D I J y i-val D I J z i|<1/2^L) :
    S.card*2^(B*L)≤costs (j-(h+w)) L n*2^(j-(h+w)) := by
  have m := p.1
  have f : A ⊆ Finset.range (2^(j+1)) := fun y t =>
    IslandPortGrove.fits w Q 0 j ((IslandPortFresh.family p).2.2 y t).1
  have c := compressed (m:=h+1+w) (D:=D) (I:=I) (J:=J) (n:=n) (B:=B)
    l (s.trans f) (fun y t => g.1 y (s t)) (fun y t => g.2.1 y (s t))
    (fun y t => g.2.2 y (s t)) (x+2^(h+1)*r) (fun y t => (p.2.2.2 y (s t)).2.1)
    (by omega) ({0} : Finset ℕ) (fun _ => 0) (by simp) (fun y t z u _ => a y t z u)
  rw [Finset.card_singleton,one_mul,show j+1-(h+1+w)=j-(h+w) by omega,
    pow_add 2 (h+1+w),mul_left_comm,show 2^(j+1)=2^(h+1+w)*2^(j-(h+w)) by
      rw [← pow_add,show h+1+w+(j-(h+w))=j+1 by omega],mul_left_comm _ (2^(h+1+w))] at c
  exact Nat.le_of_mul_le_mul_left c (Nat.two_pow_pos _)

def near (A : Finset ℕ) (D : ℕ → ℕ) (I J : ℕ → ℕ → ℕ) (n L : ℕ) (z : ℕ → ℝ) :=
  A.filter fun y => ∀ i<n, |val D I J y i-z i|<1/2^(L+1)

theorem concentration (p : Group H w Q d h x r j A) (l : 0<L)
    (g : Test A (h+1+w) (j+1) L n B D I J) (z : ℕ → ℝ) :
    (near A D I J n L z).card*2^(B*L) <
      costs (j-(h+w)) L n*A.card*(j-(h+w)+1)^2 := by
  have a := box p l g (S:=near A D I J n L z) (Finset.filter_subset _ _) (by
    intro y t Y u i v _ _
    have b := abs_lt.mp ((Finset.mem_filter.mp t).2 i v)
    have c := abs_lt.mp ((Finset.mem_filter.mp u).2 i v)
    rw [show (1:ℝ)/2^(L+1)=1/2^L/2 by rw [pow_succ];ring] at b c
    rw [abs_lt];constructor <;> linarith)
  have pos : 0<costs (j-(h+w)) L n := by
    have ne : A.Nonempty := by
      by_contra f
      have := p.2.2.1
      simp [Finset.not_nonempty_iff_eq_empty.mp f] at this
    obtain ⟨y,t⟩ := ne
    have q := box p l g (S:={y}) (Finset.singleton_subset_iff.mpr t) (by
      intro i e k f u _ _ _
      simp only [Finset.mem_singleton] at e f
      rw [e,f,sub_self,abs_zero];positivity)
    by_contra! e
    rw [Nat.eq_zero_of_le_zero e,zero_mul,Finset.card_singleton,one_mul] at q
    exact (Nat.two_pow_pos _).not_ge q
  rw [mul_assoc (costs _ _ _)]
  exact a.trans_lt (Nat.mul_lt_mul_of_pos_left p.2.2.1 pos)

theorem pairs (p : Group H w Q d h x r j A) (l : 0<L)
    (g : Test A (h+1+w) (j+1) L n B D I J) :
    (∑ y∈A, (near A D I J n L (val D I J y)).card)*2^(B*L) ≤
      A.card^2*costs (j-(h+w)) L n*(j-(h+w)+1)^2 := by
  rw [Finset.sum_mul]
  exact (Finset.sum_le_card_nsmul _ _ _ (fun y _ =>
    (concentration p l g (val D I J y)).le)).trans_eq (by rw [smul_eq_mul];ring)
#print axioms pairs
end
end IslandPortPairs
