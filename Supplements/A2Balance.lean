import BalanceLanding
-- Tighten BalanceRoot.residue and BalanceLanding.constructTimed to the class and full interval
-- from docs/clocks/BALANCED_LANDING.md lines 7–14. Original constructions are used below.
namespace BalanceLanding
open Finset UnitWord Clock24 CrossScale Competition.WordClock Q3ShellCount
variable {k m Y : ℕ} {w : List ℕ}
theorem residueOne (l : w.length = m) (d : ∀ e ∈ w, 0<e) :
    ∃ a : ℕ, a%2=1 ∧ ∀ y : ℕ, y ≡ a [MOD 2*3^(m+1)] →
      y%2=1 ∧ legal y w ∧ endpoint y w %3 = 1 := by
  let f := fun z : ℕ => if z%3=1 then (1:ℝ) else 0
  have p : Function.Periodic f (3^1) := by
    intro z
    simp [f]
  have h := kernel_mean d p
  have q := kernel_period d p
  rw [l,add_comm 1] at h q
  have e : mean 1 f = 1/3 := by
    norm_num [mean, f, sum_range_succ]
    decide
  have r : ∃ z, kernel w f z ≠ 0 := by
    by_contra! t
    rw [e, show mean (m+1) (kernel w f) = 0 by simp [mean,t]] at h
    exact (by positivity : (0:ℝ)<1/3/2^w.sum).ne h
  obtain ⟨z,hz⟩ := r
  obtain ⟨a,ha,v⟩ : ∃ a : ℕ, a%2=1 ∧ kernel w f a ≠ 0 := by
    by_cases o : z%2=1
    · exact ⟨z,o,hz⟩
    have j : Odd ((3:ℕ)^(m+1)) := Odd.pow (by decide : Odd (3:ℕ))
    have := Nat.odd_iff.mp j
    exact ⟨z+3^(m+1), by omega, by rwa [q]⟩
  refine ⟨a,ha,?_⟩
  intro y hy
  have g := hy.of_dvd (dvd_mul_left (3^(m+1)) 2)
  have s : kernel w f y ≠ 0 := by
    rw [←q.map_mod_nat y, show y % _ = _ from g, q.map_mod_nat a]
    exact v
  have t : legal y w := by
    by_contra h₁
    simp [kernel,h₁] at s
  refine ⟨(hy.of_dvd (dvd_mul_right 2 _)).trans (show a ≡ 1 [MOD 2] from ha),t,?_⟩
  by_contra c
  simp [kernel,t,f,c] at s



theorem allClassBound (P L Y r n : ℕ) (p : 0<P) (h : Y < L+P*(n+1)) :
    ((Ico L Y).filter fun x => x ≡ r [MOD P]).card ≤ n+1 := by
  let f := fun x => (x-L)/P
  rw [← card_range (n+1)]
  apply card_le_card_of_injOn f
  · intro x hx
    obtain ⟨l,u⟩ := mem_Ico.mp (mem_filter.mp hx).1
    apply mem_range.mpr
    apply (Nat.div_lt_iff_lt_mul p).mpr
    rw [Nat.mul_comm]
    omega
  · intro x hx y hy e
    obtain ⟨u,a⟩ := mem_filter.mp hx
    obtain ⟨v,b⟩ := mem_filter.mp hy
    have lx := (mem_Ico.mp u).1
    have ly := (mem_Ico.mp v).1
    have m : (x-L)%P = (y-L)%P := by
      have g := (a.trans b.symm).add (Nat.ModEq.refl (P-L%P))
      have z (t : ℕ) (o : L ≤ t) : (t+(P-L%P))%P = (t-L)%P := by
        rw [show t+(P-L%P) = (t-L)+(L/P+1)*P by
          have := Nat.mod_add_div L P
          have := Nat.mod_lt L p
          rw [Nat.add_mul,one_mul,Nat.mul_comm (L/P)]
          omega, Nat.add_mul_mod_self_right]
      change (x+(P-L%P))%P=(y+(P-L%P))%P at g
      rwa [z _ lx,z _ ly] at g
    change (x-L)/P=(y-L)/P at e
    have ax := Nat.mod_add_div (x-L) P
    rw [m,e] at ax
    have := Nat.mod_add_div (y-L) P
    omega
theorem fullClass (a : 100*(m+1)*9^m ≤ 2^k) :
    ∃ r : ℕ, let E := (Ico (2^k-2^k/(4*3^m)) (2^k)).filter (fun y => y ≡ r [MOD 2*3^(m+1)])
    (∀ y ∈ E, y%2=1 ∧ legal y (BalanceChain.word m) ∧ endpoint y (BalanceChain.word m)%3=1) ∧ E ⊆ Ico (2^(k-1)) (2^k) ∧
      2^k ≤ 48*9^m*E.card ∧ 12*9^m*E.card ≤ 2^k ∧
      m*E.card ≤ (timed k (2*m) E).card := by
  have b : 100*9^m ≤ 2^k := by
    exact le_trans (Nat.mul_le_mul_right _ (by omega)) a
  have c : 16*(m+1)*3^m ≤ 2^k :=
    (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by decide) m)).trans a
  have u : 0 < k := by
    by_contra! hk
    have : 0 < 9^m := by positivity
    rw [show k=0 by omega,pow_zero] at b
    omega

  obtain ⟨a₀,_,p⟩ := residueOne (BalanceChain.length m)
    (fun e he => by rcases BalanceChain.digits m e he with rfl|rfl <;> decide)
  let n := 2^k/(24*9^m)
  have g : 2*3^(m+1)*n ≤ 2^k/(4*3^m) := by
    apply (Nat.le_div_iff_mul_le (by positivity)).mpr
    rw [show 2*3^(m+1)*n*(4*3^m)=24*9^m*n by
      rw [pow_succ,show (9:ℕ)=3*3 by decide,mul_pow];ring]
    exact Nat.mul_div_le _ _
  have q := Nat.div_le_self (2^k) (4*3^m)
  obtain ⟨S,r,z⟩ := BalanceRoot.interval (Y:=2^k) (L:=2^k-2^k/(4*3^m)) (P:=2*3^(m+1))
    (n:=n) a₀ (by positivity) (by omega)
  let E := (Ico (2^k-2^k/(4*3^m)) (2^k)).filter (fun y => y ≡ a₀ [MOD 2*3^(m+1)])
  have low : n ≤ E.card := by
    rw [← r]
    exact card_le_card (fun y hy => mem_filter.mpr ⟨mem_Ico.mpr ⟨(z y hy).1,(z y hy).2.1⟩,(z y hy).2.2⟩)
  have high : E.card ≤ n+1 := by
    apply allClassBound _ _ _ _ _ (by positivity)
    have e : 2^k/(4*3^m)<2*3^(m+1)*(n+1) := by
      rw [Nat.div_lt_iff_lt_mul (by positivity),show 2*3^(m+1)*(n+1)*(4*3^m)=(n+1)*(24*9^m) by
        rw [pow_succ,show (9:ℕ)=3*3 by decide,mul_pow];ring]
      exact (Nat.div_lt_iff_lt_mul (by positivity)).mp (Nat.lt_succ_self _)
    omega
  have v (y) (hy : y ∈ E) : fits k (BalanceChain.word m) y := by
    obtain ⟨h₁,o⟩ := mem_filter.mp hy
    obtain ⟨s,t⟩ := mem_Ico.mp h₁
    obtain ⟨_,l,d⟩ := p y o
    have h := Nat.div_mul_le_self (2^k) (4*3^m)
    have x : 4 ≤ 4*3^m := by
      have : 0 < 3^m := by positivity
      omega
    have w := (Nat.mul_le_mul_left (2^k/(4*3^m)) x).trans h
    refine ⟨by omega,t,l,by omega,fun i p i₁ => ?_⟩
    rw [BalanceChain.length] at i₁
    rw [box,pow_succ']
    exact mem_Ico.mpr (BalanceChain.height c s t l p i₁)
  refine ⟨a₀,fun y hy => p y (mem_filter.mp hy).2,fun y hy => ?_,?_,?_,?_⟩
  · have h := (v y hy).1
    have w : 2^k = 2*2^(k-1) := by rw [←pow_succ',Nat.sub_add_cancel u]
    exact mem_Ico.mpr ⟨by omega,(v y hy).2.1⟩
  · have le := Nat.mul_le_mul_left (9^m) low
    have l : 1 ≤ n := (Nat.le_div_iff_mul_le (by positivity)).mpr (by omega)
    have v := Nat.mul_le_mul_left (9^m) l
    have h : 2^k < (n+1)*(24*9^m) :=
      (Nat.div_lt_iff_lt_mul (by positivity)).mp (Nat.lt_succ_self _)
    linarith only [v,h,le]
  · have ge := Nat.mul_le_mul_left (9^m) high
    have h : 24*9^m*n ≤ 2^k := Nat.mul_div_le _ _
    rw [Nat.mul_add, Nat.mul_one] at ge
    change 12*9^m*E.card ≤ 2^k
    rw [Nat.mul_assoc] at h ⊢
    omega
  · have l : (BalanceChain.word m).sum ≤ 2*m := by
      rw [BalanceChain.sum_word]
      clear * - m
      induction m with
      | zero => simp [BalanceChain.H,Nat.clog_one_right]
      | succ i ih => have := BalanceChain.delta i; omega
    simpa [BalanceChain.length] using countTimed v l

#print axioms residueOne
#print axioms allClassBound
#print axioms fullClass
end BalanceLanding

namespace BalanceLanding
open UnitWord
theorem residueExact {m : ℕ} {w : List ℕ} (l : w.length = m) (d : ∀ e ∈ w, 0<e) :
    ∃ a : ℕ, ∀ y : ℕ, y ≡ a [MOD 2*3^(m+1)] ↔
      y%2=1 ∧ legal y w ∧ endpoint y w %3 = 1 := by
  obtain ⟨a,ha,p⟩ := residueOne l d
  obtain ⟨_,la,pa⟩ := p a (Nat.ModEq.refl _)
  refine ⟨a,fun y => ⟨p y,?_⟩⟩
  rintro ⟨hy,ly,py⟩
  have f := (RootGap.gapSum ly).trans (RootGap.gapSum la).symm
  unfold factor at f
  rw [l] at f
  have g : 3^m * endpoint a w + 2^w.sum * y = 3^m * endpoint y w + 2^w.sum * a := by
    have f' : (3:ℝ)^m * endpoint a w + 2^w.sum * y = 3^m * endpoint y w + 2^w.sum * a := by
      field_simp at f
      linarith
    exact_mod_cast f'
  have h : endpoint a w ≡ endpoint y w [MOD 3] := pa.trans py.symm
  have h' := h.mul_left' (3^m)
  rw [← pow_succ] at h'
  have s := Nat.ModEq.add_left_cancel h' (by rw [g])
  have cp : Nat.Coprime 2 (3^(m+1)) := Nat.Coprime.pow_right _ (by decide)
  apply (Nat.modEq_and_modEq_iff_modEq_mul cp).mp
  refine ⟨hy.trans ha.symm,?_⟩
  apply Nat.ModEq.mul_left_cancel' (c:=2^w.sum) (by positivity)
  apply (Nat.modEq_and_modEq_iff_modEq_mul (cp.pow_left w.sum)).mp
  exact ⟨by simp [Nat.ModEq],s⟩
#print axioms residueExact
end BalanceLanding
