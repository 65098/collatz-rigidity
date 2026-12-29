-- Lean 4.30.0-rc2. The same actual opposite-colour sources pass all tests on one interval.
import StripScale
namespace StripJoint
open StripSlab StripRoom StripManyMass StripMany StripExtensions Classical StripSigned
open SafeSources PrefixMass Filter StripNoise StripScale
noncomputable section

def both (h i g n J r x X : ℕ) :=
  middle h i n r ∩ rows (h/8) i g n J x X

theorem retain {h i g n J r x X : ℕ} (s : Start (h/8) i g x X)
    (p : 32*radius n≤g) (q : 6*J+17*g≤n) (b : 16*(h+1)^2≤(n+1)^6)
    (l : 2^n<2*(h+1)^2*(middle h i n r).card) :
    2^n<4*(h+1)^2*(both h i g n J r x X).card := by
  let M := middle h i n r
  let R := rows (h/8) i g n J x X
  let U := both h i g n J r x X
  have w : M ∪ R ⊆ Finset.range (2^n) := Finset.union_subset
    (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have a : M.card+R.card≤2^n+U.card := by
    rw [← Finset.card_union_add_card_inter]
    exact Nat.add_le_add_right ((Finset.card_le_card w).trans_eq (Finset.card_range _)) _
  have e : (M.card:ℝ)+R.card≤2^n+(U.card:ℝ) := by exact_mod_cast a
  have v : (2:ℝ)^n<2*((h:ℝ)+1)^2*(M.card:ℝ) := by exact_mod_cast l
  have z : (16:ℝ)*((h:ℝ)+1)^2 ≤ ((n:ℝ)+1)^6 := by exact_mod_cast b
  have y := dense s p q
  have er : 4/((n:ℝ)+1)^6 ≤ 1/(4*((h:ℝ)+1)^2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)];linarith
  have t := (le_div_iff₀ (by positivity)).mp ((sub_le_sub_left er (1:ℝ)).trans y)
  rw [sub_mul,one_mul,div_mul_eq_mul_div,one_mul,sub_le_comm,le_div_iff₀ (by positivity)] at t
  have k := mul_le_mul_of_nonneg_left e (by positivity : 0≤4*((h:ℝ)+1)^2)
  change ((2:ℕ)^n<4*(h+1)^2*U.card)
  have f : (2:ℝ)^n<4*((h:ℝ)+1)^2*(U.card:ℝ) := by
    change ((2:ℝ)^n-R.card)*(4*((h:ℝ)+1)^2)≤2^n at t
    linarith only [t,v,k]
  exact_mod_cast f

def Joint (h i g r x X : ℕ) :=
  let n := size h g
  let J := n/24
  K i<g ∧ g≤StripClock.span h ∧ h/2≤ i ∧ i+n≤h ∧
  ((x=r ∧ X=r+1) ∨ (x=r+1 ∧ X=r)) ∧ Start (h/8) i g x X ∧
  (∀ t<2^n, 2^h≤r+2^i*t ∧ r+2^i*t<2*2^h) ∧
  32*radius n≤g ∧ 6*J+17*g≤n ∧
  2^n<4*(h+1)^2*(both h i g n J r x X).card

set_option exponentiation.threshold 6400 in
theorem forced (bad : ∃ x, 0<x ∧ ¬GateTest.Converges x) :
    ∃ᶠ h in atTop, ∃ i g r x X, Joint h i g r x X := by
  refine ((SafeSources.often bad).and_eventually (eventually_ge_atTop (2^6144))).mono ?_
  intro h hg
  obtain ⟨a,l⟩ := hg
  have e := unrestricted (pool h) h
  have t : 0<(pool h).card := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt a)
  obtain ⟨x,k⟩ := Finset.card_pos.mp (show 0<((pool h).filter (Rich (pool h) h)).card by omega)
  obtain ⟨p,q⟩ := Finset.mem_filter.mp k
  have hp : 6144≤h.log2 := (Nat.le_log2 (by
    have := (Nat.two_pow_pos 6144).trans_le l;omega : h≠0)).mpr l
  have hl := high hp
  obtain ⟨i,g,c,d,f,_,u⟩ := room hl p
  have kp := (Finset.mem_filter.mp (Finset.mem_filter.mp p).1).2
  have sh : i≤6*(h/8+IslandLadderLog.step h) := by
    rcases u with y|y
    · exact short hl (fun j => kp.1.2 (.inl j)) y.1
    exact short hl (fun j => kp.1.2 (.inr j)) y.1
  obtain ⟨m,z,w,b⟩ := fits hp c f sh d
  obtain ⟨r,n,a1,v⟩ := block p q m a
  rcases u with y|y
  · have st := carry y n.symm (Nat.ModEq.add_right 1 n.symm)
    exact ⟨i,g,r,r,r+1,c,d,f,m,.inl ⟨rfl,rfl⟩,st,a1,z,w,retain st z w b v⟩
  have st := carry y (Nat.ModEq.add_right 1 n.symm) n.symm
  exact ⟨i,g,r,r+1,r,c,d,f,m,.inr ⟨rfl,rfl⟩,st,a1,z,w,retain st z w b v⟩
#print axioms retain
#print axioms forced
end
end StripJoint
