-- Lean 4.30.0-rc2. Exact code lengths of oriented correction differences.
import StripPrice
import IslandPortSplit
import PathBudget
namespace StripCode
open StripExtensions StripPrice IslandRestart Clock24 CrossScale Classical Real
open IslandPortAverage IslandPortLock IslandPortSplit LockBudget
noncomputable section

def label (D i x X t d : ℕ) :=
  err (X+2^i*t) D (i+d) - err (x+2^i*t) D i

theorem iffLabel {D i X t u d e : ℕ} (x : ℕ)
    (a : First D (X+2^i*t) (i+d)) (b : First D (X+2^i*u) (i+e)) :
    label D i x X t d = label D i x X u e ↔ d=e ∧ t%2^d=u%2^d := by
  unfold label
  rw [shift x D i t,shift x D i u,sub_left_inj]
  constructor
  · intro h
    have l : i+min d e≤ i+d := by omega
    have r : i+min d e≤ i+e := by omega
    have v := recover l r h
    have de : d=e := by
      rcases lt_trichotomy d e with w|w|w
      · exact False.elim (b.2 (i+d) (by omega) ((agreeHit D v (by omega : i+d≤ i+min d e)).mp a.1))
      · exact w
      exact False.elim (a.2 (i+e) (by omega) ((agreeHit D v (by omega : i+e≤ i+min d e)).mpr b.1))
    subst e
    rw [min_self,pow_add] at v
    exact ⟨rfl,Nat.ModEq.mul_left_cancel' (Nat.two_pow_pos i).ne' (Nat.ModEq.add_left_cancel' X v)⟩
  · rintro ⟨rfl,w⟩
    apply preErr D _ le_rfl
    rw [pow_add]
    exact Nat.ModEq.add_left X ((show t ≡ u [MOD 2^d] from w).mul_left' (2^i))

def seen (D i x X t m : ℕ) (r : ℝ) :=
  ∃ d, m≤d ∧ First D (X+2^i*t) (i+d) ∧ label D i x X t d=r

def branch (D i x X n m : ℕ) (r : ℝ) :=
  (Finset.range (2^n)).filter (fun t => seen D i x X t m r)

theorem chain {m n : ℕ} (l : m≤n) (D i x X : ℕ) (r : ℝ) :
    Chain (branch D i x X n m r) n m := by
  let A := branch D i x X n m r
  have w : Locks A 0 m := by
    intro t a u b _
    obtain ⟨d,h,q,p⟩ := (Finset.mem_filter.mp a).2
    obtain ⟨e,_,s,v⟩ := (Finset.mem_filter.mp b).2
    exact Nat.ModEq.of_dvd (Nat.pow_dvd_pow 2 h) (((iffLabel x q s).mp (p.trans v.symm)).2)
  have start : Chain A m m := by simpa using Chain.lock Chain.zero w (Nat.zero_le _)
  suffices ∀ j, m≤j → Chain A j m from this n l
  intro j j0
  induction j,j0 using Nat.le_induction with
  | base => exact start
  | succ _ _ ih => exact Chain.skip ih

theorem spread {D i g x X : ℕ} (p : 0<g) (q : Start D i g x X)
    (Y : Finset ℝ)
    (v : ∀ t∈passes D i g x X, ∀ d, First D (X+2^i*t) (i+d) → label D i x X t d∈Y) :
    (1-4/exp (g/2048:ℝ))*2^(7*g-5) ≤ (Y.card:ℝ) := by
  let U := branch D i x X (16*g) (7*g-5)
  have h : ∀ t∈passes D i g x X, 1≤∑ r∈Y, if t∈U r then (1:ℝ) else 0 := by
    intro t a
    obtain ⟨l,f⟩ := Finset.mem_filter.mp a
    obtain ⟨d,b,_,w,_,z,_⟩ := f.2.2
    let r := label D i x X t d
    have s : r∈Y := v t a d z.firstR
    have m : t∈U r := Finset.mem_filter.mpr ⟨l,d,by omega,z.firstR,rfl⟩
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast (show 1 ≤ (Y.filter fun r => t∈U r).card from
      Finset.card_pos.mpr ⟨r,Finset.mem_filter.mpr ⟨s,m⟩⟩)
  have l := price p q Y U (fun _ => 7*g-5) (fun _ => 1)
    (fun _ _ => by norm_num) h (fun _ _ => Finset.filter_subset _ _)
    (fun r _ => chain (by omega) _ _ _ _ r)
  rw [Finset.sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)] at l
  exact l

theorem forceRare {D i g x X : ℕ} (p : 0<g) (q : Start D i g x X)
    {F : ℕ → Finset ℕ}
    (f : ∀ t∈passes D i g x X, F t ⊆ Finset.range (16*g))
    (w : ∀ t∈passes D i g x X, ∀ j∈F t, ∀ u∈passes D i g x X,
        t%2^j=u%2^j → t%2^(j+1)=u%2^(j+1)) :
    ((∑ t∈passes D i g x X, ((2:ℝ)^(F t).card-1))/2^(16*g)) ≤ 4/exp (g/2048:ℝ) := by
  have v : ∑ t∈passes D i g x X, (2:ℝ)^(F t).card ≤ 2^(16*g) := by
    exact_mod_cast (PathBudget.bound (Finset.filter_subset _ _) f w)
  rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,mul_one,div_le_iff₀ (by positivity)]
  have r := (le_div_iff₀ (by positivity)).mp (dense p q)
  linarith

#print axioms iffLabel
#print axioms spread
#print axioms forceRare
end
end StripCode
