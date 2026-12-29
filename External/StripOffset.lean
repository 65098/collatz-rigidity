-- Lean 4.30.0-rc2. Uniform in two integer offsets, no colour hypothesis.
import StripLiftCount
namespace StripOffset
open OddCharge CrossScale Clock24 IslandRestart StripPadic StripLiftRisk Classical
noncomputable section

def Risk (H i j x y : ℕ) : Prop :=
  (i≠j ∨ odds x i≠odds y j) ∧ run x i ≡ run y j [MOD 2^(H-max i j)]
theorem projection {H i j x y t u : ℕ} (l : i<H) (r : j<H)
    (s : y+2^i≤x+2^H) (S : x+2^i≤y+2^H)
    (b : run x i ≠ run y j)
    (e : run (x+2^H*t) i=run (y+2^H*u) j) : Risk H i j x y := by
  rw [slope _ _ l.le,slope _ _ r.le] at e
  constructor
  · by_contra! n
    obtain ⟨rfl,m⟩ := n
    have v : run y i < run x i+3^odds x i*(2^(H-i)) := by
      apply Nat.lt_of_mul_lt_mul_left (a:=2^i)
      rw [mul_add,show 2^i*(3^odds x i*2^(H-i))=3^odds x i*2^H by
        rw [mul_left_comm,← pow_add,Nat.add_sub_of_le l.le]]
      have z := small y i
      rw [← m] at z
      have w := Nat.pow_lt_pow_right (by decide : 1<2) l
      apply z.trans_le
      have d := Nat.mul_le_mul_left (3^odds x i) s
      rw [mul_add _ x (2^H)] at d
      exact d.trans (Nat.add_le_add_right (ordered x i) _)
    have g : run x i < run y i+3^odds x i*2^(H-i) := by
      apply Nat.lt_of_mul_lt_mul_left (a:=2^i)
      rw [mul_add,show 2^i*(3^odds x i*2^(H-i))=3^odds x i*2^H by
        rw [mul_left_comm,← pow_add,Nat.add_sub_of_le l.le]]
      have o := ordered y i
      unfold base at o;rw [← m] at o
      have p := Nat.pow_le_pow_right (by decide : 0<2) l.le
      apply (small x i).trans_le
      have d := Nat.mul_le_mul_left (3^odds x i) S
      rw [mul_add _ y (2^H)] at d
      exact d.trans (Nat.add_le_add_right o _)
    rw [← m,← mul_assoc,← mul_assoc] at e
    rcases lt_trichotomy t u with w|w|w
    · have h := Nat.mul_le_mul_left (3^odds x i*2^(H-i)) (show t+1≤u from w)
      rw [Nat.mul_succ] at h;omega
    · subst u;exact b (Nat.add_right_cancel e)
    have h := Nat.mul_le_mul_left (3^odds x i*2^(H-i)) (show u+1≤t from w)
    rw [Nat.mul_succ] at h;omega
  have f (a d t : ℕ) (v : d≤max i j) : 2^(H-max i j) ∣ 3^a*(2^(H-d)*t) :=
    dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 (by omega)) _) _
  unfold Nat.ModEq
  have w := congrArg (·%2^(H-max i j)) e
  simpa only [Nat.add_mod, Nat.mod_eq_zero_of_dvd (f (odds x i) i t (le_max_left _ _)),
    Nat.mod_eq_zero_of_dvd (f (odds y j) j u (le_max_right _ _)),Nat.add_zero,Nat.mod_mod] using w


theorem distance {H i j x y A B : ℕ} (w : max i j≤H) (p : x<y)
    (a : Risk H i j (x+A) (x+B)) (b : Risk H i j (y+A) (y+B)) (e : x%2^max i j=y%2^max i j) :
    2^H≤8*(max i j+1)*(y-x) := by
  obtain ⟨t,u⟩ := (Nat.modEq_iff_dvd' p.le).mp e
  have z : 0<t := by by_contra! l;rw [show t=0 by omega,mul_zero] at u;omega
  have m : y=x+2^(max i j)*t := by omega
  have h := b.2
  rw [m,Nat.add_right_comm x _ A,Nat.add_right_comm x _ B,slope _ _ (le_max_left i j),slope _ _ (le_max_right i j)] at h
  have k := Nat.ModEq.sub (Nat.le_add_right _ _) (Nat.le_add_right _ _) h a.2
  rw [Nat.add_sub_cancel_left,Nat.add_sub_cancel_left] at k
  have l := spaced z (oddLe (x+A) i) (oddLe (x+B) j) a.1 k
  rw [u,mul_left_comm]
  simpa only [← pow_add,Nat.add_sub_of_le w] using Nat.mul_le_mul_left (2^(max i j)) l

def bucket (A B H i j : ℕ) :=
  (Finset.range (2^H)).filter fun x => Risk H i j (x+A) (x+B)
def watch (A B H T : ℕ) := (StripLiftCount.cells T).biUnion fun p => bucket A B H p.1 p.2
open StripLiftCount (cells)
theorem one (A B : ℕ) {H i j : ℕ} (q : max i j≤H) :
    (bucket A B H i j).card ≤ 2^(max i j)*(8*(max i j+1)) := by
  let M := max i j
  let c := 8*(M+1)
  have sep {x y : ℕ} (a : x∈bucket A B H i j) (b : y∈bucket A B H i j) (l : x<y)
      (r : x%2^M=y%2^M) (e : c*x/2^H=c*y/2^H) : False := by
    have v := distance q l (Finset.mem_filter.mp a).2 (Finset.mem_filter.mp b).2 r
    change 2^H≤c*(y-x) at v
    rw [Nat.mul_sub] at v
    have u := Nat.mod_add_div (c*x) (2^H)
    have w := Nat.mod_add_div (c*y) (2^H)
    rw [e] at u
    have := Nat.mod_lt (c*y) (Nat.two_pow_pos H)
    omega
  rw [← Finset.card_range (2^max i j),← Finset.card_range (8*(max i j+1)),← Finset.card_product]
  apply Finset.card_le_card_of_injOn (fun x => (x%2^M,c*x/2^H))
  · intro x a
    refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (Nat.two_pow_pos _)),
      Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr ?_)⟩
    exact Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp (Finset.mem_filter.mp a).1)
      (by positivity : 0<c)
  intro x a y b e
  have d : x%2^M=y%2^M := congrArg Prod.fst e
  have f : c*x/2^H=c*y/2^H := congrArg Prod.snd e
  rcases lt_trichotomy x y with l|l|l
  · exact (sep a b l d f).elim
  · exact l
  exact (sep b a l d.symm f.symm).elim

theorem count (A B : ℕ) {H T : ℕ} (l : T≤H) :
    (watch A B H T).card≤8*(T+1)^3*2^T := by
  apply Finset.card_biUnion_le.trans
  calc
    _ ≤ ∑ _p∈cells T, 2^T*(8*(T+1)) := by
      apply Finset.sum_le_sum
      intro p a
      have b := Finset.mem_product.mp a
      have m : max p.1 p.2≤T := max_le (Nat.le_of_lt_succ (Finset.mem_range.mp b.1))
        (Nat.le_of_lt_succ (Finset.mem_range.mp b.2))
      apply (one A B (m.trans l)).trans
      exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) m) (by omega)
    _ = _ := by simp only [cells,Finset.sum_const,smul_eq_mul,Finset.card_product,Finset.card_range];ring


theorem avoid {h x i j t u A B T : ℕ} (q : x<2^(h+1)) (w : x∉watch A B (h+1) T)
    (l : i≤T) (r : j≤T) (f : T≤h) (a1 : A≤2^h) (b1 : B≤2^h)
    (b : run (x+A) i ≠ run (x+B) j) :
    run (x+A+2^(h+1)*t) i ≠ run (x+B+2^(h+1)*u) j := by
  intro a
  have o := Nat.pow_le_pow_right (by decide : 0<2) (l.trans f)
  have v := projection (H:=h+1) (by omega) (by omega)
    (by rw [pow_succ];omega) (by rw [pow_succ];omega) b a
  exact w (Finset.mem_biUnion.mpr ⟨(i,j),Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le l),Finset.mem_range.mpr (Nat.lt_succ_of_le r)⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr q,v⟩⟩)
#print axioms count
#print axioms avoid
end
end StripOffset
