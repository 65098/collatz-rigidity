-- Lean 4.30.0-rc2. Fix both ends of each integer and vary only a middle block.
import StripRoom
import PrefixMass
namespace StripSlab
open StripExtensions StripPrice StripRoom IslandRestart Clock24 CrossScale StripSigned
open SafeSources PrefixMass Classical Filter
noncomputable section

def middle (h i n r : ℕ) :=
  (Finset.range (2^n)).filter (fun t => r+2^i*t∈pool h)

theorem shell {h x : ℕ} (p : x∈pool h) : 2^h≤x ∧ x<2*2^h := by
  have s := Finset.mem_filter.mp (Finset.mem_filter.mp p).1
  exact ⟨s.2.1.1.1,Finset.mem_range.mp s.1⟩

theorem block {h i n x : ℕ} (a : x∈pool h) (b : Rich (pool h) h x) (l : i+n≤h)
    (v : 2^h<(h+1)^2*(pool h).card) :
    ∃ r, r%2^i=x%2^i ∧ (∀ t<2^n, 2^h≤r+2^i*t ∧ r+2^i*t<2*2^h) ∧
      2^n < 2*(h+1)^2*(middle h i n r).card := by
  let A := (pool h).filter (fun y => y%2^i=x%2^i)
  let f := fun y : ℕ => y/2^(i+n)
  let Q := 2^(h-(i+n))
  let F := fun j => A.filter (fun y => f y=j)
  have w : Q*2^(i+n)=2^h := by unfold Q;rw [← pow_add,Nat.sub_add_cancel l]
  have s : A.image f ⊆ Finset.Ico Q (2*Q) := by
    intro y u
    obtain ⟨z,t,rfl⟩ := Finset.mem_image.mp u
    obtain ⟨lo,hi⟩ := shell (Finset.mem_filter.mp t).1
    apply Finset.mem_Ico.mpr
    unfold f
    rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos _),Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _),
      mul_assoc 2 Q,w]
    exact ⟨lo,hi⟩
  have ne : A.Nonempty := ⟨x,Finset.mem_filter.mpr ⟨a,rfl⟩⟩
  obtain ⟨z,hz,best⟩ := Finset.exists_max_image (A.image f) (fun j => (F j).card) (ne.image f)
  have t : A.card ≤ Q*(F z).card := by
    calc
      A.card = ∑ j ∈ A.image f, (F j).card :=
        Finset.card_eq_sum_card_fiberwise (f := f) (fun _ hx => Finset.mem_image_of_mem f hx)
      _ ≤ (A.image f).card • (F z).card := Finset.sum_le_card_nsmul _ _ _ best
      _ ≤ Q*(F z).card := by
        rw [smul_eq_mul]
        apply Nat.mul_le_mul_right
        have u := Finset.card_le_card s
        rw [Nat.card_Ico] at u;omega
  let r := x%2^i + 2^(i+n)*z
  have pair (y : ℕ) : y%2^i+2^(i+n)*(y/2^(i+n))+2^i*(y/2^i%2^n)=y := by
    have v := Nat.mod_add_div y (2^(i+n))
    rw [pow_add,Nat.mod_mul] at v
    rw [pow_add,add_right_comm];exact v
  have inc : (F z).card ≤ (middle h i n r).card := by
    have e (y : ℕ) (k : y∈F z) : r+2^i*(y/2^i%2^n)=y := by
      obtain ⟨u,g⟩ := Finset.mem_filter.mp k
      have e := (Finset.mem_filter.mp u).2
      unfold r;rw [← e,← g];exact pair y
    apply Finset.card_le_card_of_injOn (fun y => y/2^i%2^n)
    · intro y k
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (Nat.two_pow_pos _)),
        (e y k).symm ▸ (Finset.mem_filter.mp (Finset.mem_filter.mp k).1).1⟩
    intro y u Y U d
    have eq := congrArg (fun j => r+2^i*j) d
    exact (e y u).symm.trans (eq.trans (e Y U))
  refine ⟨r,?_,?_,?_⟩
  · unfold r;rw [pow_add,mul_assoc,Nat.add_mul_mod_self_left,Nat.mod_mod]
  · intro y k
    have o := Finset.mem_Ico.mp (s hz)
    have p := Nat.mul_le_mul_right (2^(i+n)) o.1
    have j := Nat.mul_le_mul_right (2^(i+n)) (show z+1≤2*Q by omega)
    rw [Nat.succ_mul,mul_assoc 2 Q,w] at j
    have m := Nat.mul_le_mul_left (2^i) (show y+1≤2^n by omega)
    rw [Nat.mul_succ,← pow_add] at m
    have e := Nat.mod_lt x (Nat.two_pow_pos i)
    rw [w] at p
    unfold r;rw [mul_comm _ z];omega
  · have u : (pool h).card ≤ 2*2^i*A.card := b i (by omega)
    have o := v.trans_le (Nat.mul_le_mul_left _ (u.trans (Nat.mul_le_mul_left _
      (t.trans (Nat.mul_le_mul_left _ inc)))))
    apply Nat.lt_of_mul_lt_mul_left (a:=Q*2^i)
    rw [mul_assoc,← pow_add,w]
    exact o.trans_eq (by ring)

theorem carry {D i g x X y Y : ℕ} (q : Start D i g x X)
    (m : x%2^i=y%2^i) (n : X%2^i=Y%2^i) : Start D i g y Y := by
  have e (z : ℕ) : odds z i=odds (z%2^i) i := by
    simpa only [Nat.mod_add_div] using (DeepFork.shadow (z%2^i) (z/2^i) i).1
  exact ⟨⟨(IslandPortSplit.agreeHit D m le_rfl).mp q.1.1,
    fun j h s => q.1.2 j h ((IslandPortSplit.agreeHit D m h.le).mpr s)⟩,
    fun j h s => q.2.1 j h ((IslandPortSplit.agreeHit D n h).mpr s),
    by rw [e Y,← n,← e X,e y,← m,← e x,q.2.2]⟩

def Slab (h i g r : ℕ) :=
  K i<g ∧ g≤StripClock.span h ∧ h/2≤ i ∧ i+16*g≤h ∧
  (Start (h/8) i g r (r+1) ∨ Start (h/8) i g (r+1) r) ∧
  (∀ t<2^(16*g), 2^h≤r+2^i*t ∧ r+2^i*t<2*2^h) ∧
  2^(16*g) < 2*(h+1)^2*(middle h i (16*g) r).card

theorem forced (bad : ∃ x, 0<x ∧ ¬GateTest.Converges x) :
    ∃ᶠ h in atTop, ∃ i g r, Slab h i g r := by
  refine ((SafeSources.often bad).and_eventually (eventually_ge_atTop (2^128))).mono ?_
  intro h hg
  obtain ⟨a,l⟩ := hg
  have e := unrestricted (pool h) h
  have t : 0<(pool h).card := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt a)
  obtain ⟨x,k⟩ := Finset.card_pos.mp (show 0<((pool h).filter (Rich (pool h) h)).card by omega)
  obtain ⟨p,q⟩ := Finset.mem_filter.mp k
  obtain ⟨i,g,c,d,f,m,u⟩ := room l p
  obtain ⟨r,n,w,v⟩ := block p q m a
  refine ⟨i,g,r,c,d,f,m,?_,w,v⟩
  rcases u with y|y
  · exact .inl (carry y n.symm (Nat.ModEq.add_right 1 n.symm))
  exact .inr (carry y (Nat.ModEq.add_right 1 n.symm) n.symm)
#print axioms block
#print axioms forced
end
end StripSlab
