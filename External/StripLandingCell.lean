-- Lean 4.30.0-rc2. Fixed overflight budget and common first landing give one odd label.
import StripLandingTail
namespace StripLandingCell
open StripLandingTail CrossScale Clock24 OddCharge FloorVisits Finset Classical
open InverseExit LandingTile SummitResidue PrimitiveRoots
noncomputable section

def floor (w : ℕ) := level (16*(w+18))
theorem factor (w : ℕ) : (2^w:ℕ)*(240000*decay (16*(w+18))) ≤ (1:ℝ) := by
  have h : (19/20:ℝ)^16 ≤ 1/2 := by norm_num
  unfold decay
  rw [pow_mul]
  apply (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) h (w+18)) (by norm_num))
    (by positivity)).trans
  push_cast
  rw [one_div,inv_pow,pow_add]
  field_simp
  norm_num

def node (j w z q i x : ℕ) :=
  2^j≤x ∧ x<2^(j+1) ∧ run x i=z ∧ odds x i=q ∧ 2^w*loss x i≤top x i

def slot (j z q a : ℕ) := MobileLedger.clock (a*(3^q*2^j)) z

theorem clocks {j w z q i x : ℕ} (v : node j w z q i x) (p : 1≤w) :
    slot j z q 1=i ∨ slot j z q 2=i := by
  obtain ⟨l,u,a,b,c⟩ := v
  have e := ForkCollision.lossEq x i
  have g := (Nat.mul_le_mul_right (loss x i) (Nat.pow_le_pow_right (by decide : 0<2) p)).trans c
  change 2*loss x i≤top x i at g
  rw [b] at e
  unfold top at g e
  rw [a] at g e
  have r := Nat.mul_le_mul_left (3^q) l
  rw [pow_succ'] at u
  have t := Nat.mul_lt_mul_of_pos_left u (by positivity : 0<3^q)
  rw [mul_left_comm] at t
  unfold slot
  rw [one_mul]
  by_cases h : 2^i*z < 2*(3^q*2^j)
  · exact .inl (MobileLedger.canonical ⟨by omega,h⟩)
  exact .inr (MobileLedger.canonical ⟨by omega,by omega⟩)

theorem close {j w z q i x y : ℕ} (a : node j w z q i x) (b : node j w z q i y)
    (e : w≤j+1) : y-x < 2^(j+1-w) := by
  obtain ⟨_,_,u,p,c⟩ := a
  obtain ⟨_,h,v,f,_⟩ := b
  have t := ForkCollision.lossEq x i
  have r := ordered y i
  unfold base top at r
  unfold top at t c
  rw [u,p] at t
  rw [u] at c
  rw [v,f] at r
  have g : (2^w-1)*(2^i*z)≤2^w*(3^q*x) := by
    rw [Nat.sub_mul,one_mul,← t,mul_add] 
    rw [← t] at c
    omega
  have k := (Nat.mul_le_mul_left (2^w-1) r).trans g
  rw [mul_left_comm,mul_left_comm (2^w)] at k
  have n := Nat.le_of_mul_le_mul_left k (by positivity : 0<3^q)
  rw [Nat.sub_mul,one_mul] at n
  apply Nat.lt_of_mul_lt_mul_left (a:=2^w)
  rw [Nat.mul_sub,← pow_add,Nat.add_sub_of_le e]
  omega

def fixed (L A K z x : ℕ) := ∃ i t a, Landing L x z i ∧
    FirstHigh A z a t ∧ odds x i + odds z t=K

theorem two {w L j : ℕ} (l : floor w≤L) (p : 1≤w) (A K z : ℕ) :
    ∃ q, ∀ x, 2^j≤x → x<2^(j+1) → fixed L A K z x →
      ∃ a∈({1,2}:Finset ℕ), node j w z q (slot j z q a) x := by
  by_cases g : ∃ a t, FirstHigh A z a t
  · obtain ⟨a,t,f⟩ := g
    refine ⟨K-odds z t,fun x b c v => ?_⟩
    obtain ⟨i,s,d,r,h,m⟩ := v
    obtain ⟨rfl,rfl⟩ := highUnique f h
    have u : node j w z (K-odds z t) i x := ⟨b,c,r.1,by omega,cheap r l (factor w)⟩
    rcases clocks u p with e|e
    · exact ⟨1,by simp,by rwa [e]⟩
    · exact ⟨2,by simp,by rwa [e]⟩
  exact ⟨0,fun x _ _ v => by obtain ⟨_,t,a,_,u,_⟩ := v;exact (g ⟨a,t,u⟩).elim⟩
theorem count {j w z q i h : ℕ} {S : Finset ℕ} (e : h+w≤j+1)
    (p : ∀ x∈S, node j w z q i x ∧ Bad h (x%2^h)) :
    S.card ≤ 2^(j+1-w-h)*tally (Bad h) (2^h) := by
  let D := j+1-w
  let Y := (range (2^D)).filter (fun x => Bad h (x%2^h))
  have u : S.card≤Y.card := by
    apply card_le_card_of_injOn (fun x => x%2^D)
    · intro x v
      refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (Nat.two_pow_pos _)),?_⟩
      rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by unfold D;omega : h≤D))]
      exact (p _ v).2
    have b {x y} (a : x∈S) (c : y∈S) (g : x%2^D=y%2^D) (l : x<y) : False := by
      have r : 2^D≤y-x := Nat.le_of_dvd (by omega) ((Nat.modEq_iff_dvd' l.le).mp g)
      exact (close (p x a).1 (p y c).1 (by omega)).not_ge r
    intro x a y c g
    rcases lt_trichotomy x y with l|l|l
    · exact (b a c g l).elim
    · exact l
    exact (b c a g.symm l).elim
  have f := AdjacentSmall.repeatCount (Bad h) (2^h) (Nat.two_pow_pos _) (2^(D-h))
  rw [← pow_add,Nat.sub_add_cancel (by unfold D;omega : h≤D)] at f
  apply u.trans
  rw [← f]
  exact_mod_cast (StripLaw.count (fun x => Bad h (x%2^h)) (2^D)).symm.le

theorem batch {w L j h : ℕ} (l : floor w≤L) (p : 1≤w) (A K : ℕ)
    (e : h+w≤j+1) (S Z : Finset ℕ)
    (u : ∀ x∈S, 2^j≤x ∧ x<2^(j+1) ∧ Bad h (x%2^h) ∧ ∃ z∈Z, fixed L A K z x) :
    S.card ≤ Z.card*(2*(2^(j+1-w-h)*tally (Bad h) (2^h))) := by
  have s : S ⊆ Z.biUnion (fun z => S.filter (fixed L A K z)) := by
    intro x b
    obtain ⟨z,a,g⟩ := (u x b).2.2.2
    exact mem_biUnion.mpr ⟨z,a,mem_filter.mpr ⟨b,g⟩⟩
  apply (card_le_card s).trans
  apply card_biUnion_le.trans
  apply (sum_le_card_nsmul _ _ (2*(2^(j+1-w-h)*tally (Bad h) (2^h))) (fun z _ => ?_)).trans
  · rw [smul_eq_mul]
  obtain ⟨q,g⟩ := two (j:=j) l p A K z
  let V : Finset ℕ := {1,2}
  let R := fun a => S.filter (node j w z q (slot j z q a))
  have v : S.filter (fixed L A K z) ⊆ V.biUnion R := by
    intro x b
    obtain ⟨m,o⟩ := mem_filter.mp b
    obtain ⟨a,d,t⟩ := g x (u x m).1 (u x m).2.1 o
    exact mem_biUnion.mpr ⟨a,d,mem_filter.mpr ⟨m,t⟩⟩
  apply (card_le_card v).trans
  apply card_biUnion_le.trans
  apply (sum_le_card_nsmul _ _ (2^(j+1-w-h)*tally (Bad h) (2^h)) (fun a _ => ?_)).trans
  · rw [smul_eq_mul,show V.card=2 by decide]
  exact count (i:=slot j z q a) (z:=z) (q:=q) e (fun x m =>
    ⟨(mem_filter.mp m).2,(u x (mem_filter.mp m).1).2.2.1⟩)

#print axioms factor
#print axioms two
#print axioms close
#print axioms batch
end
end StripLandingCell
