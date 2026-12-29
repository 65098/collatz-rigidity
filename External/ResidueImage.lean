import ResidueDecode
namespace ResidueImage
open Finset Classical Clock24 CrossScale SyracuseBalance ResidueLoad ResidueClip
open NearLanding NearSites ResidueBand ResidueDecode FluxSites HeightGain
noncomputable section
variable {k n D C b s M Q m : ℕ} {J : ℕ → ℕ}

def clean (n k D C : ℕ) (J : ℕ → ℕ) (b : ℕ) :=
  (FluxRemainder.rest n k (J b) b D C).filter (interior k b)

theorem bounded (n k D C : ℕ) (J : ℕ → ℕ) : Bounded (clean n k D C J) :=
  fun _ _ a => ResidueBridge.bounded _ (mem_filter.mp (mem_filter.mp a).1).1

theorem trimLower (a : 32*C ≤ k) (p : k ≤ b)
    (h : 2^b ≤ 8*C*(FluxRemainder.rest n k (J b) b D C).card) :
    2^b ≤ (16*C+1)*(clean n k D C J b).card := by
  have e : 32*C*(2^(b-k)) ≤ 2^b := by
    have v : k < 2^k := Nat.lt_two_pow_self
    apply (Nat.mul_le_mul_right _ (a.trans v.le)).trans
    rw [←pow_add,Nat.add_sub_of_le p]
  have r : ∀ z ∈ FluxRemainder.rest n k (J b) b D C, z ≤ 2^b := by
    intro z Z
    exact (mem_Icc.mp (mem_filter.mp (sub _ _ _ _ _ _ (mem_filter.mp Z).1)).1).2
  have w := Nat.mul_le_mul_left (16*C) (trim (k:=k) _ r)
  unfold clean
  linarith only [e,h,w,Nat.zero_le ((FluxRemainder.rest n k (J b) b D C).filter (interior k b)).card]

theorem exactValue (d : k*k+k ≤ n) (v : M ≤ k) (S : s ∈ band n k M)
    {r : Z s} {z : ℕ} (Z : z ∈ fiber (clean n k D C J) b s r) :
    3^s ≤ 2*r.val ∧ run z b = r.val ∧ r.val ≤ 2^(b-b/8+1) ∧ ¬Safe (J b) r.val := by
  obtain ⟨u,w,q⟩ := mem_filter.mp Z
  obtain ⟨h,p⟩ := mem_filter.mp u
  obtain ⟨t,i,g⟩ := mem_filter.mp h
  have l := (mem_Icc.mp (mem_filter.mp (sub _ _ _ _ _ _ t)).1).1
  subst s
  obtain ⟨e,o⟩ := decode (large d v S) p l
  have j : r.val = run z b := by rw [←q,ZMod.val_natCast,Nat.mod_eq_of_lt o]
  rw [j]
  exact ⟨e,rfl,i,g⟩

def block (n k D C : ℕ) (J : ℕ → ℕ) (Q m s : ℕ) :=
  (kept (clean n k D C J) (cuts n k) Q m s).image (fun r => r.val)

def pool (n k D C : ℕ) (J : ℕ → ℕ) (M Q m : ℕ) :=
  (band n k M).biUnion (block n k D C J Q m)

theorem witness {A : Family} {B : Finset ℕ} {r : Z s} (h : r ∈ kept A B Q m s) :
    ∃ b ∈ B, (fiber A b s r).Nonempty ∧
      2^b ≤ Q*B.card*3^s*(fiber A b s r).card := by
  have e := (mem_filter.mp h).2.1
  unfold load at e
  by_cases u : B.Nonempty
  · obtain ⟨b,a,g⟩ := exists_max_image B (fun b => ((fiber A b s r).card:ℝ)/2^b) u
    have w := sum_le_sum (s:=B) g
    rw [sum_const,nsmul_eq_mul] at w
    have t := e.trans (mul_le_mul_of_nonneg_left w (by positivity))
    rw [←mul_div_assoc,←mul_div_assoc,le_div_iff₀ (by positivity),one_mul] at t
    have j : 2^b ≤ Q*B.card*3^s*(fiber A b s r).card := by
      rw [show Q*B.card*3^s*(fiber A b s r).card =
        Q*3^s*(B.card*(fiber A b s r).card) by ring]
      exact_mod_cast t
    refine ⟨b,a,card_pos.mp ?_,j⟩
    by_contra! f
    rw [show (fiber A b s r).card = 0 by omega,mul_zero] at j
    exact (Nat.two_pow_pos b).not_ge j
  norm_num [not_nonempty_iff_eq_empty.mp u] at e

theorem interval (d : k*k+k ≤ n) (v : M ≤ k) (S : s ∈ band n k M)
    {y : ℕ} (Y : y ∈ block n k D C J Q m s) :
    3^s ≤ 2*y ∧ y < 3^s ∧ ∃ b ∈ cuts n k, y ≤ 2^(b-b/8+1) ∧ ¬Safe (J b) y := by
  obtain ⟨r,h,rfl⟩ := mem_image.mp Y
  obtain ⟨b,B,⟨z,Z⟩,_⟩ := witness h
  obtain ⟨a,_,q,g⟩ := exactValue d v S Z
  exact ⟨a,r.val_lt,b,B,q,g⟩
#print axioms interval
end
end ResidueImage
