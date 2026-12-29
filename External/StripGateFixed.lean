-- Lean 4.30.0-rc2. One pair of heights, four fixed clocks and
-- four fixed odd counts, one fixed common overlap word.
import StripGateMono
namespace StripGateFixed
open StripGateClock StripGatePixel StripGateDual StripGateBridge StripGateOverlap
open StripGateCore ForestGateFamily ForestGateUniversal GateTest FloorVisits
open CrossScale Clock24 Finset Filter Classical
noncomputable section

abbrev Data := (ℕ × ℕ) × (ℕ × ℕ)
abbrev Color := (Data × Data) × (ℕ × ℕ)
def stamps (h : ℕ) : Finset Data :=
  let J := range (6*h+1)
  (J ×ˢ J) ×ˢ (J ×ˢ J)
def colors (h : ℕ) : Finset Color := (stamps h ×ˢ stamps h) ×ˢ (range 2 ×ˢ range 3)
def fixed (n y z v : ℕ) (c : Data) :=
  Landing (2^height n) y z c.1.1 ∧ Landing (2^height n) (y+1) v c.2.1 ∧
  odds y c.1.1=c.1.2 ∧ odds (y+1) c.2.1=c.2.2 ∧ Converges z ∧ ¬Converges v
def left (n h z : ℕ) (c : Color) :=
  phase h (precision n) z c.1.1.1.1 c.1.1.1.2-c.2.1
def right (n k v : ℕ) (c : Color) :=
  phase k (precision n) v c.1.2.2.1 c.1.2.2.2-c.2.2
def realPair (n h k : ℕ) (c : Color) (p : ℕ × ℕ) :=
  ∃ y z v, y∈both h ∧ prefixAt y k∈both k ∧
    fixed n y p.1 v c.1.1 ∧ fixed n (prefixAt y k) z p.2 c.1.2 ∧
    left n h p.1 c=digit h (precision n) y ∧
    right n k p.2 c=digit k (precision n) (prefixAt y k)

theorem stamp {x i j h} (l : i≤6*h) (r : j≤6*h) :
    ((i,odds x i),(j,odds (x+1) j))∈stamps h := by
  have g : ∀ y t, odds y t≤t := by
    intro y t
    induction t with
    | zero => exact le_rfl
    | succ t ih => rw [odds];omega
  exact mem_product.mpr ⟨mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le l),
    mem_range.mpr (Nat.lt_succ_of_le ((g x i).trans l))⟩,
    mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le r),
    mem_range.mpr (Nat.lt_succ_of_le ((g (x+1) j).trans r))⟩⟩

theorem paint {n h k y z v} (a : 5000≤n) (p : InBlock h n) (q : InBlock k n)
    (l : k<h) (e : bridge n h k y z v) : ∃ c∈colors h, realPair n h k c (z,v) := by
  obtain ⟨s,t,i,j,f,g⟩ := e
  obtain ⟨P,R,T⟩ := pair s (tune a p).1
  obtain ⟨Q,U,V⟩ := pair t (tune a q).1
  have B := pinBoth s (tune a p).1 T
  have C := pinBoth t (tune a q).1 V
  obtain ⟨u,b,x,d,A⟩ := T
  obtain ⟨m,r,X,o,W⟩ := V
  have eq := ForestGatePaths.time f A.1
  have eq' := ForestGatePaths.time g W.2.1
  subst u;subst r
  have E := f.1.symm.trans A.1.1
  have E' := g.1.symm.trans W.2.1.1
  subst x;subst o
  let Y := prefixAt y k
  let u := digit h (precision n) y
  let r := digit k (precision n) Y
  let c : Color := ((((i,odds y i),(b,odds (y+1) b)),((m,odds Y m),(j,odds (Y+1) j))),P-u,U-r)
  have H := Nat.mul_le_mul_left 6 l.le
  refine ⟨c,mem_product.mpr ⟨mem_product.mpr ⟨stamp A.2.2.1 A.2.2.2.1,
    stamp (W.2.2.1.trans H) (W.2.2.2.1.trans H)⟩,
    mem_product.mpr ⟨mem_range.mpr ?_,mem_range.mpr ?_⟩⟩,y,X,d,s,t,
    ⟨f,A.2.1,rfl,rfl,A.2.2.2.2.1,A.2.2.2.2.2.1⟩,
    ⟨W.1,g,rfl,rfl,W.2.2.2.2.1,W.2.2.2.2.2.1⟩,?_,?_⟩
  · change P-u<2;unfold u;omega
  · change U-r<3;unfold r Y;omega
  · change phase h _ z i (odds y i)-(P-u)=u
    rw [← A.2.2.2.2.2.2.1];unfold u;omega
  change phase k _ v j (odds (Y+1) j)-(U-r)=r
  unfold r Y
  rw [← W.2.2.2.2.2.2.2];omega

theorem cost : ∀ᶠ n : ℕ in atTop, ∀ h, InBlock h n → ∀ k, n≤h-k →
    2*(colors h).card*2^(h-k-n/2)≤2^(h-k-n/4) := by
  have s := tendsto_pow_const_div_const_pow_of_one_lt 48 (by norm_num : (1:ℝ)<2)
  obtain ⟨N,p⟩ := eventually_atTop.mp (s.eventually
    (gt_mem_nhds (by positivity : (0:ℝ)<1/(2^32*8^48))))
  filter_upwards [eventually_ge_atTop (max (4*N) 12)] with n v
  intro h e k l
  have u := p (n/4) (by omega)
  rw [div_lt_div_iff₀ (by positivity) (by positivity),one_mul] at u
  have t : 2^32*(n+2)^48≤2^(n/4) := by
    apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (show n+2≤n/4*8 by omega) 48)).trans
    rw [mul_pow,mul_left_comm]
    exact_mod_cast u.le
  have m : 2*(colors h).card≤2^(n/4) := by
    simp only [colors,stamps,card_product,card_range]
    apply le_trans _ t
    have b := e.2
    have j : 0<(n+2)^6 := by positivity
    apply le_trans (b:=12*(6*h+1)^8) (le_of_eq (by ring))
    apply le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (show 6*h+1≤7*(n+2)^6 by omega) 8))
    rw [mul_pow,← pow_mul,← mul_assoc]
    exact Nat.mul_le_mul_right _ (by decide)
  apply le_trans (Nat.mul_le_mul_right _ m)
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)


def topWord (n h k : ℕ) (c : Color) (z : ℕ) :=
  left n h z c % 2^(precision n-(h-k))
def lowWord (n h k : ℕ) (c : Color) (v : ℕ) :=
  right n k v c / 2^(h-k)
theorem common {n h k c e} (a : 5000≤n) (p : InBlock h n) (q : InBlock k n)
    (l : k<h) (u : realPair n h k c e) : topWord n h k c e.1 = lowWord n h k c e.2 := by
  obtain ⟨y,_,_,_,_,_,_,g,r⟩ := u
  rw [topWord,lowWord,g,r]
  have f := (tune a q).1
  exact overlap l ((show h-k≤(n+2)^6-(n+1)^6 by have := p.2;have := q.1;omega).trans
    (tune a p).2.1) (by unfold valid span at f;omega) _

theorem forced (bad : ∃ x, 0<x ∧ ¬Converges x) :
    ∃ᶠ n in atTop, ∃ h k, InBlock h n ∧ InBlock k n ∧ n≤h-k ∧
      ∃ c∈colors h, ∃ i, ∃ S : Edges, S.Nonempty ∧ stable (2^(h-k-n/2)) S ∧
        ∀ e∈S, realPair n h k c e ∧ topWord n h k c e.1=i ∧ lowWord n h k c e.2=i := by
  apply ((StripGateDegree.forced bad).and_eventually
    (cost.and (eventually_ge_atTop 5000))).mono
  rintro n ⟨⟨h,k,S,p,q,r,u,s,v⟩,b,a⟩
  have l : k<h := by omega
  have z (e) (m : e∈S) : ∃ c∈colors h, realPair n h k c e := by
    obtain ⟨y,t⟩ := (v e m).2.2
    exact paint a p q l t
  obtain ⟨c,w,T,_,d,g,j⟩ := StripGateMono.mono u s (colors h) (realPair n h k) z (b h p k r)
  obtain ⟨i,U,o,x,f,t⟩ := StripGateMono.block d g (topWord n h k c)
    (lowWord n h k c) (fun _ m => common a p q l (j _ m))
  exact ⟨h,k,p,q,r,c,w,i,U,x,f,fun e m => ⟨j e (o m),t e m⟩⟩

#print axioms paint
#print axioms cost
#print axioms common
#print axioms forced
end
end StripGateFixed
