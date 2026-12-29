-- Lean 4.30.0-rc2. Propagate a mixed pre/post meeting to the next real landing.
import StripPoolBeyond
namespace StripPoolClock
open GuardDualFuture ForestGateFamily GuardDualTable StripNearTest StripPreSpan
open StripPoolAfter StripPoolSample StripPoolCharge FloorVisits CrossScale Clock24 Finset Classical
noncomputable section
variable {n x y z v i j t u : ℕ}
def floorAt (n : ℕ) := prec n*horizon n
def early (n : ℕ) := height n/400
def Alive (n z d : ℕ) := d≤horizon n/2 ∧ ∀ k<d, floorAt n≤run z k
def Within (n z t i : ℕ) := Alive n z (i-t)
theorem limits (a : 2^128≤n) :
    M n≤horizon n/2 ∧ early n≤horizon n/2 ∧ 2^early n*floorAt n≤2^(height n-1) := by
  have w : 6*(n+2)+4≤speed n := by
    rw [speed,Nat.le_div_iff_mul_le (by decide : 0<2000),height,Nat.le_div_iff_mul_le (by decide : 0<10)]
    have l : 1000000≤n := by omega
    clear a
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le l;ring_nf;omega
  have m : M n≤horizon n/2 := by
    rw [Nat.le_div_iff_mul_le (by decide : 0<2)]
    apply le_trans _ (Nat.pow_le_pow_right (by decide : 0<2) w)
    have e := Nat.pow_le_pow_left (Nat.lt_two_pow_self : n+2<2^(n+2)).le 6
    rw [pow_add,pow_mul'];unfold M
    have := Nat.pow_pos (Nat.two_pow_pos (n+2)) (n:=6);omega
  refine ⟨m,le_trans ?_ m,?_⟩
  · unfold early height M;have := Nat.pow_le_pow_left (show n+1≤n+2 by omega) 6;omega
  unfold early floorAt prec horizon
  rw [← pow_add,←pow_add]
  unfold g speed at *
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem free (a : 2^128≤n) (s : z∈shell n) (e : i≤t+early n) :
    Within n z t i := by
  obtain ⟨_,m,f⟩ := limits a
  refine ⟨by omega,?_⟩
  intro k l
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos k)
  apply (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<2)
    (show k≤early n by omega))).trans
  exact f.trans ((mem_Ioc.mp s).1.le.trans ((Nat.le_mul_of_pos_left z
    (by positivity : 0<3^odds z k)).trans (OddCharge.ordered z k)))

theorem pay (b : Alive n x i) : High (prec n) x i := by
  intro k l
  exact (Nat.mul_le_mul_left _ (by have := b.1;omega : i≤horizon n)).trans (b.2 k l)
theorem deny (s : Strong n x y) (b : Alive n x i) (c : Alive n y j) :
    run x i ≠ run y j := by
  intro e
  apply s.2
  refine ⟨i,by have := b.1;omega,j,by have := c.1;omega,pay b,pay c,?_⟩
  rw [e]; exact ⟨Nat.mul_le_mul_right _ (Nat.le_succ _),Nat.mul_le_mul_right _ (Nat.le_succ _)⟩

theorem mixed (a : 2^128≤n) (s : Strong n x z) (b : Alive n x i)
    (h : Landing (2^height n) y z t) (m : t≤M n) (l : j≤t) :
    run x i ≠ run y j := by
  intro e
  obtain ⟨k,_,f⟩ := limits a
  have r : floorAt n≤2^height n :=
    (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos (early n))).trans
      (f.trans (Nat.pow_le_pow_right (by decide) (Nat.sub_le ..)))
  have d : i+(t-j)≤horizon n := by have := b.1;omega
  have high : High (prec n) x (i+(t-j)) := by
    intro q p
    apply (Nat.mul_le_mul_left (prec n) d).trans
    rcases lt_or_ge q i with u|u
    · exact b.2 q u
    rw [show q=i+(q-i) by omega,shifted,e,←shifted]
    exact r.trans (h.2.2 _ (by omega)).le
  apply s.2
  refine ⟨_,d,0,Nat.zero_le _,high,fun u t => by omega,?_⟩
  rw [shifted,e,←shifted,Nat.add_sub_of_le l,h.1,run]
  exact ⟨Nat.mul_le_mul_right _ (Nat.le_succ _),Nat.mul_le_mul_right _ (Nat.le_succ _)⟩

theorem whole (a : 2^128≤n) (s : Strong n z v) (l : Landing (2^height n) x z t)
    (r : Landing (2^height n) y v u) (p : t≤M n) (q : u≤M n)
    (b : Within n z t i) (c : Within n v u j) : run x i ≠ run y j := by
  rcases le_total t i with g|g
  · have e : run x i = run z (i-t) := by rw [← l.1,←shifted,Nat.add_sub_of_le g]
    rw [e]
    rcases le_total j u with f|f
    · exact mixed a s b r q f
    rw [show run y j=run v (j-u) by rw [←r.1,←shifted,Nat.add_sub_of_le f]]
    exact deny s b c
  rcases le_total u j with h|h
  · rw [show run y j=run v (j-u) by rw [←r.1,←shifted,Nat.add_sub_of_le h]]
    exact Ne.symm (mixed a (StripPoolAfter.symm s) c l p g)
  intro e
  have ht : Landing (2^height n) (run x i) z (t-i) := ⟨by rw [←shifted,Nat.add_sub_of_le g,l.1],
    l.2.1,fun k b => by rw [←shifted];exact l.2.2 _ (by omega)⟩
  have hu : Landing (2^height n) (run y j) v (u-j) := ⟨by rw [←shifted,Nat.add_sub_of_le h,r.1],
    r.2.1,fun k b => by rw [←shifted];exact r.2.2 _ (by omega)⟩
  rw [e] at ht
  have d : t-i=u-j := by
    rcases lt_trichotomy (t-i) (u-j) with t0|t0|t0
    · exact ((hu.2.2 _ t0).not_ge (ht.1.trans_le ht.2.1)).elim
    · exact t0
    exact ((ht.2.2 _ t0).not_ge (hu.1.trans_le hu.2.1)).elim
  rw [d] at ht
  have := ht.1.symm.trans hu.1
  exact s.1 (by unfold StripFuzzySpan.Around;omega)

#print axioms limits
#print axioms free
#print axioms mixed
#print axioms whole
end
end StripPoolClock
