import TransferCodes
import Q1SyncWindow
import HighTarget
namespace Assembly
open RankAudit RankAudit.Clock Q2Audit Finset
open scoped Classical
theorem hockey (n d : ℕ) : ∑ i ∈ range n, i.choose d = n.choose (d+1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,ih,Nat.choose_succ_succ,add_comm]

theorem topUpper (Y b d : ℕ) (hy : 2*3^d < Y) :
    let W := highWindow (fun _ => Y) (fun _ => b) d
    (∑ y ∈ W.targets, (top (W.rows y) y d).card) ≤
      2*d.centralBinom*(Y/3^d+1) := by
  intro W
  let A := W.targets.sigma (fun y => top (W.rows y) y d)
  let B := (range (2*d+1)).sigma (fun t => codes t d ×ˢ range (Y/3^d+1))
  let f := fun z : Σ _ : ℕ, ℕ × ℕ =>
    let x := z.2.1+2^(z.1+1)*z.2.2
    Sigma.mk (β:=fun _ : ℕ => ℕ) (run x z.1) x
  have sub : A ⊆ B.image f := by
    rintro ⟨y,x⟩ hx
    obtain ⟨m,a⟩ := mem_sigma.mp hx
    obtain ⟨u,eq⟩ := mem_filter.mp a
    obtain ⟨l,o,_⟩ := mem_tree.mp u
    obtain ⟨t,g,c⟩ := realise x d o
    change S^[d] x = y at eq
    have e : run x t = y := g.trans eq
    obtain ⟨lo,hi⟩ := mem_Ico.mp (mem_filter.mp m).1
    change Y ≤ y at lo
    change y < 2*Y at hi
    have te : t < 2*d+1 := by
      by_contra! bad
      have low : 2^(2*d+1) ≤ 2^t := Nat.pow_le_pow_right (by decide) bad
      rw [pow_succ,pow_mul,show (2:ℕ)^2=4 by rfl] at low
      have h := (boundsRun x t).2
      rw [e,c] at h
      have xl : 3^d*x ≤ 4^d*Y := (Nat.mul_le_mul_left _ l).trans (Nat.mul_div_le _ _)
      linarith only [xl,h,show 0 ≤ (3:ℕ)^d by positivity, Nat.mul_le_mul_left (2^t) lo,Nat.mul_le_mul_right Y low,
        Nat.mul_lt_mul_of_pos_left hy (by positivity : 0 < 2^t)]
    have k : x/2^(t+1) ≤ Y/3^d := by
      obtain ⟨a,b'⟩ := lift_run t (x%2^(t+1)) (2*(x/2^(t+1)))
      rw [← mul_assoc,← pow_succ,Nat.mod_add_div] at a b'
      rw [← b',c,e] at a
      apply Nat.le_div_iff_mul_le (by positivity) |>.mpr
      nlinarith
    refine mem_image.mpr ⟨⟨t,x%2^(t+1),x/2^(t+1)⟩,mem_sigma.mpr
      ⟨mem_range.mpr te,mem_product.mpr ⟨(codeMod _ _ _).mpr
        ⟨c,by rw [e];exact shell_odd m⟩,mem_range.mpr (Nat.lt_succ_of_le k)⟩⟩,?_⟩
    simp only [f,Nat.mod_add_div,e]
  have bd := (card_le_card sub).trans card_image_le
  simp only [A,B,card_sigma,card_product,card_range,Q3Transfer.codesExact,← sum_mul,hockey] at bd
  apply bd.trans
  apply Nat.mul_le_mul_right
  rw [Nat.choose_succ_succ,two_mul d.centralBinom]
  exact Nat.add_le_add (Nat.choose_le_centralBinom _ _) (Nat.choose_le_centralBinom _ _)
#print axioms topUpper
