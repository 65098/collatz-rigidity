import BalanceChain
import BalanceRoot
import FloorRestart

/-! Same-shell first hits, counted by root and nonempty inverse prefix. -/
namespace BalanceLanding
open UnitWord Finset Clock24 CrossScale Competition.WordClock Q3ShellCount
variable {k y j m : ℕ} {w : List ℕ}

theorem block {e x z Y : ℕ} (o : x%2=1) (a : 2^e*z=3*x+1) (l : Y ≤ x)
    (r : Y ≤ 2*z) (u : j < e) : Y ≤ run x j := by
  cases j with
  | zero => exact l
  | succ i =>
    obtain ⟨s,h⟩ := Nat.exists_eq_add_of_le (show i+1≤e from u.le)
    have v : 1≤s := by omega
    have q : run x 1=2^i*(2^s*z) := by
      change T x=_
      rw [h,pow_add,pow_succ',mul_assoc,mul_assoc] at a
      unfold T
      rw [if_neg (by omega)]
      omega
    rw [Nat.add_comm,shifted,q,(evenBlock i _ 1 0).2.1]
    exact r.trans (Nat.mul_le_mul_right z (Nat.pow_le_pow_right (by decide : 0<2) v))

def source (y : ℕ) (w : List ℕ) (j : ℕ) := endpoint y (w.take j)

theorem first (h : legal y w) (d : 2^k≤2*y)
    (a : ∀ i, 0 < i → i≤w.length → 2^k ≤ source y w i)
    (u : j ≤ w.length) :
    ∀ t < (w.take j).sum, 2^k ≤ run (source y w j) t := by
  induction j with
  | zero => simp
  | succ i ih =>
    have l : i < w.length := u
    have e := List.take_succ_eq_append_getElem l
    have b := (RecordSplit.legal_append ..).mp (e ▸ RootGap.partialLegal h (i+1) :
      legal y (w.take i ++ [w[i]]))
    have f : source y w (i+1) = endpoint (source y w i) [w[i]] := by
      unfold source
      rw [e,RecordSplit.endpoint_append]
    have r : 2^k ≤ 2*source y w i := by
      cases i with
      | zero => exact d
      | succ i => exact (a _ (by omega : 0 < i+1) (by omega)).trans (by omega)
    intro t ht
    by_cases p : t < w[i]
    · have g := rebuild (source y w i) [w[i]] (show legal (source y w i) [w[i]] from b.2)
      have c := a _ (by omega : 0 < i+1) u
      rw [f] at c ⊢
      cases g with
      | cons o _ eq tail =>
        cases tail
        exact block o eq c r p
    rw [e,List.sum_append,List.sum_singleton] at ht
    have v := (FloorWord.read b.2).1
    rw [List.sum_singleton] at v
    rw [show t=w[i]+(t-w[i]) by omega,shifted,f]
    unfold source
    rw [v]
    exact ih l.le _ (by omega)


theorem parity (h : legal y w) (p : 0 < j) (u : j ≤ w.length) :
    source y w j % 2 = 1 := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  have c := RootGap.partialLegal h (i+1)
  unfold source
  have e := List.take_succ_eq_append_getElem (show i < w.length from u)
  rw [e] at c ⊢
  rw [RecordSplit.endpoint_append]
  have b := ((RecordSplit.legal_append ..).mp c).2
  have g := rebuild _ [_] (show legal _ [w[i]] from b)
  cases g
  assumption

theorem unit (h : legal y w) (v : endpoint y w %3 ≠ 0) (u : j ≤ w.length) :
    source y w j %3 ≠ 0 := by
  rcases u.eq_or_lt with e|l
  · simpa [source,e] using v
  have c := RootGap.partialLegal h (j+1)
  rw [List.take_succ_eq_append_getElem l] at c
  have b := ((RecordSplit.legal_append ..).mp c).2
  have r : 2^w[j]*source y w j %3=1 := b.2.1
  intro p
  rw [Nat.mul_mod,p,mul_zero] at r
  contradiction

variable {E : Finset ℕ}

def fits (k : ℕ) (w : List ℕ) (y : ℕ) :=
  2^k≤2*y ∧ y < 2^k ∧ legal y w ∧ endpoint y w %3 ≠ 0 ∧
  ∀ i, 0 < i → i≤w.length → source y w i ∈ box k


open Classical in
noncomputable def timed (k t : ℕ) (E : Finset ℕ) :=
  (FloorRestart.hits k k E).filter fun x =>
    ∃ i ≤ t, run x i ∈ E ∧ ∀ j < i, 2^k ≤ run x j

theorem subset (t : ℕ) : timed k t E ⊆ FloorRestart.hits k k E := by
  classical
  exact filter_subset _ _

theorem countTimed {t : ℕ} (h : ∀ y ∈ E, fits k w y) (l₁ : w.sum ≤ t) :
    w.length*E.card ≤ (timed k t E).card := by
  classical
  let A := Ioc 0 w.length ×ˢ E
  let f := fun q : ℕ × ℕ => source q.2 w q.1
  have g (q) (hq : q ∈ A) :
      f q ∈ timed k t E ∧
      run (f q) (w.take q.1).sum=q.2 ∧ odds (f q) (w.take q.1).sum=q.1 ∧
      q.2 < 2^k ∧ ∀ t < (w.take q.1).sum, 2^k ≤ run (f q) t := by
    obtain ⟨r,m⟩ := mem_product.mp hq
    obtain ⟨p,u⟩ := mem_Ioc.mp r
    obtain ⟨d,l,b,v,a⟩ := h q.2 m
    have s := first b d (fun i c e => (mem_Ico.mp (a i c e)).1) u
    obtain ⟨x,z⟩ := FloorWord.read (RootGap.partialLegal b q.1)
    rw [List.length_take_of_le u] at z

    have c : (w.take q.1).sum ≤ t := by
      have j := congrArg List.sum (List.take_append_drop q.1 w)
      rw [List.sum_append] at j
      omega
    exact ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨a _ p u,parity b p u,unit b v u,_,x.symm ▸ m,s⟩,
      _,c,x.symm ▸ m,s⟩,x,z,l,s⟩
  have r : Set.InjOn f A := by
    intro a ha b hb e
    obtain ⟨_,x,t,l,u⟩ := g a ha
    obtain ⟨_,y,s,d,v⟩ := g b hb
    rw [e] at x t
    have c : (w.take a.1).sum=(w.take b.1).sum := by
      rcases lt_trichotomy (w.take a.1).sum (w.take b.1).sum with i|i|i
      · exact False.elim (l.not_ge (x ▸ v _ i))
      · exact i
      · have m := u _ i
        rw [e,y] at m
        omega
    rw [c] at x t
    exact Prod.ext (t.symm.trans s) (x.symm.trans y)
  have d := card_le_card (show A.image f ⊆ timed k t E from
    image_subset_iff.mpr fun q hq => (g q hq).1)
  rw [card_image_of_injOn r] at d
  simpa [A] using d

theorem count (h : ∀ y ∈ E, fits k w y) :
    w.length*E.card ≤ (FloorRestart.hits k k E).card := by
  exact (countTimed h (le_refl _)).trans (card_le_card (subset _))

theorem constructTimed (a : 100*(m+1)*9^m ≤ 2^k) :
    ∃ E : Finset ℕ, E ⊆ Ico (2^(k-1)) (2^k) ∧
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

  obtain ⟨a₀,_,p⟩ := BalanceRoot.residue (BalanceChain.length m)
    (fun e he => by rcases BalanceChain.digits m e he with rfl|rfl <;> decide)
  let n := 2^k/(24*9^m)
  have g : 2*3^(m+1)*n ≤ 2^k/(4*3^m) := by
    apply (Nat.le_div_iff_mul_le (by positivity)).mpr
    rw [show 2*3^(m+1)*n*(4*3^m)=24*9^m*n by
      rw [pow_succ,show (9:ℕ)=3*3 by decide,mul_pow];ring]
    exact Nat.mul_div_le _ _
  have q := Nat.div_le_self (2^k) (4*3^m)
  obtain ⟨E,r,z⟩ := BalanceRoot.interval (Y:=2^k) (L:=2^k-2^k/(4*3^m)) (P:=2*3^(m+1))
    (n:=n) a₀ (by positivity) (by omega)
  have v (y) (hy : y ∈ E) : fits k (BalanceChain.word m) y := by
    obtain ⟨s,t,o⟩ := z y hy
    obtain ⟨_,l,d⟩ := p y o
    have h := Nat.div_mul_le_self (2^k) (4*3^m)
    have x : 4 ≤ 4*3^m := by
      have : 0 < 3^m := by positivity
      omega
    have w := (Nat.mul_le_mul_left (2^k/(4*3^m)) x).trans h
    refine ⟨by omega,t,l,d,fun i p i₁ => ?_⟩
    rw [BalanceChain.length] at i₁
    rw [box,pow_succ']
    exact mem_Ico.mpr (BalanceChain.height c s t l p i₁)
  refine ⟨E,fun y hy => ?_,?_,?_,?_⟩
  · have h := (v y hy).1
    have w : 2^k = 2*2^(k-1) := by rw [←pow_succ',Nat.sub_add_cancel u]
    exact mem_Ico.mpr ⟨by omega,(v y hy).2.1⟩
  · rw [r]
    have l : 1 ≤ n := (Nat.le_div_iff_mul_le (by positivity)).mpr (by omega)
    have v := Nat.mul_le_mul_left (9^m) l
    have h : 2^k < (n+1)*(24*9^m) :=
      (Nat.div_lt_iff_lt_mul (by positivity)).mp (Nat.lt_succ_self _)
    linarith only [v,h]
  · rw [r]
    have h : 24*9^m*n ≤ 2^k := Nat.mul_div_le _ _
    linarith only [h,show 0 ≤ 2^k from Nat.zero_le _]
  · have l : (BalanceChain.word m).sum ≤ 2*m := by
      rw [BalanceChain.sum_word]
      clear * - m
      induction m with
      | zero => simp [BalanceChain.H,Nat.clog_one_right]
      | succ i ih => have := BalanceChain.delta i; omega
    simpa [BalanceChain.length] using countTimed v l

theorem construct (a : 100*(m+1)*9^m ≤ 2^k) :
    ∃ E : Finset ℕ, E ⊆ Ico (2^(k-1)) (2^k) ∧
      2^k ≤ 48*9^m*E.card ∧ 12*9^m*E.card ≤ 2^k ∧
      m*E.card ≤ (FloorRestart.hits k k E).card := by
  obtain ⟨E,u,l,r,h⟩ := constructTimed a
  exact ⟨E,u,l,r,h.trans (card_le_card (subset _))⟩

#print axioms constructTimed
#print axioms first
#print axioms count
#print axioms construct
end BalanceLanding
