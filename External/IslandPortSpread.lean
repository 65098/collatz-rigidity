-- Lean 4.30.0-rc2. Sparse exceptional levels for a single heavy path.
import IslandPortSplit
namespace IslandPortSpread
open IslandPortBranch IslandPortShear IslandRestart IslandPortSplit Classical
noncomputable section
def sameSkew (x D j k y : ℕ) := ∃ J K, First D y J ∧ First D (y+1) K ∧
    skew x D j k=skew y D J K

theorem nest {x y D j k i : ℕ} (s : First D x j) (t : First D (x+1) k)
    (a : min j k ≤ i) (e : y%2^i=x%2^i) (p : sameSkew x D j k y) :
    y%2^max j k=x%2^max j k := by
  obtain ⟨J,K,u,v,w⟩ := p
  have z (n : ℕ) (l : n≤max j k) : x%2^n=y%2^n := by
    induction n with
    | zero => simp [Nat.mod_one]
    | succ n ih =>
      by_cases h : n < i
      · have d := Nat.pow_dvd_pow 2 (show n+1 ≤ i by omega)
        rw [← Nat.mod_mod_of_dvd x d,← e,Nat.mod_mod_of_dvd y d]
      exact splitBit (ih (by omega)) s u t v (by omega) l w
  exact (z _ le_rfl).symm

theorem spread {S : Finset ℕ} {x D j k i : ℕ} (s : First D x j) (t : First D (x+1) k)
    (a : min j k ≤ i) (b : i<max j k) (v : ¬thin S x i) :
    4*((node S x i).filter (sameSkew x D j k)).card < 3*(node S x i).card := by
  have g : (node S x i).filter (sameSkew x D j k) ⊆ node S x (i+1) := by
    intro y h
    obtain ⟨p,q⟩ := Finset.mem_filter.mp h
    obtain ⟨m,e⟩ := Finset.mem_filter.mp p
    have r := nest s t a e q
    have d := Nat.pow_dvd_pow 2 b
    exact Finset.mem_filter.mpr ⟨m,by rw [← Nat.mod_mod_of_dvd y d,r,Nat.mod_mod_of_dvd x d]⟩
  exact (Nat.mul_le_mul_left 4 (Finset.card_le_card g)).trans_lt (lt_of_not_ge v)

theorem forced {S : Finset ℕ} {h : ℕ} (p : ∀ y∈S, 2^h≤y ∧ y<2*2^h)
    (q : 2^h<(h+1)^2*S.card) :
    ∃ x∈S, ∃ E : Finset ℕ, 2^E.card<(h+1)^4 ∧
      (∀ i≤h, S.card≤2^i*(node S x i).card) ∧
      ∀ i<h, i∉E → ∀ D j k, First D x j → First D (x+1) k →
        min j k ≤ i → i<max j k →
        4*((node S x i).filter (sameSkew x D j k)).card < 3*(node S x i).card := by
  have n : S.Nonempty := by by_contra z;simp [Finset.not_nonempty_iff_eq_empty.mp z] at q
  obtain ⟨x,m,r⟩ := branch S h n
  refine ⟨x,m,(Finset.range h).filter (thin S x),?_,fun i l => (r i l).1,?_⟩
  · have c : node S x h ⊆ {x} := by
      intro y v
      obtain ⟨u,e⟩ := Finset.mem_filter.mp v
      obtain ⟨a,b⟩ := p x m
      obtain ⟨d,f⟩ := p y u
      have z : 0<2^h := Nat.two_pow_pos _
      rw [Nat.mod_eq_sub_mod d,Nat.mod_eq_sub_mod a,Nat.mod_eq_of_lt (by omega : y-2^h<2^h),
        Nat.mod_eq_of_lt (by omega : x-2^h<2^h)] at e
      exact Finset.mem_singleton.mpr (by omega)
    have l : (node S x h).card≤1 := (Finset.card_le_card c).trans (by simp)
    have w := (r h le_rfl).2
    change 2^debt S x h<(h+1)^4
    apply Nat.lt_of_mul_lt_mul_right (a:=S.card^2)
    apply lt_of_le_of_lt (w.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left l 2)))
    have v := Nat.pow_lt_pow_left q (by decide : 2≠0)
    rw [mul_pow,← pow_mul (h+1),show 2*2=4 by decide,← pow_mul,mul_comm h 2,pow_mul] at v
    simpa using v
  intro i l v D j k s t a b
  exact spread s t a b (fun w => v (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr l,w⟩))
#print axioms forced
end
end IslandPortSpread
