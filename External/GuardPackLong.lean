-- Lean 4.30.0-rc2. Arbitrary offsets including consecutive columns.
import GuardPackLocal
import OddCharge
namespace GuardPackLong
open GuardPackLocal Finset Classical CrossScale Clock24 SummitResidue OddCharge
noncomputable section
theorem third (x t : ℕ) : 3*top x t+3^odds x t≤3*base x t+3^odds x t*2^t := by
  induction t with
  | zero => simp [top,base,run,odds]
  | succ t ih =>
    rcases update x t with ⟨a,b,c⟩|⟨a,b,c⟩
    · rw [b,c,odds,a,add_zero,pow_succ 2,← mul_assoc (3^odds x t) (2^t)]
      omega
    rw [b,c,odds,a,pow_succ 3,pow_succ 2]
    have g := Nat.le_mul_of_pos_left (2^t) (show 0<3^odds x t by positivity)
    nlinarith only [ih,g]
theorem close {x y t w : ℕ} (u : 0<w) (p : t≤w) (l : x≤y+1)
    (e : odds x t=odds y t) : run x t<run y t+slope x w t := by
  have a := third x t
  have b := ordered y t
  unfold top base at a b
  rw [← e] at b
  have k : 2+2^t<3*2^w := by
    have := Nat.pow_le_pow_right (by decide : 0<2) p
    have := Nat.pow_le_pow_right (by decide : 0<2) u
    omega
  apply Nat.lt_of_mul_lt_mul_left (a:=2^t)
  have z : 2^t*slope x w t=3^odds x t*2^w := by
    rw [GuardPackLocal.slope,mul_left_comm,← pow_add,Nat.add_sub_of_le p]
  rw [mul_add,z]
  linarith only [a,b,Nat.mul_lt_mul_of_pos_left k (by positivity : 0<3^odds x t),
    Nat.mul_le_mul_left (3^odds x t) l]
theorem single {w r t v a b x y : ℕ} (_l : r<2^w) (h : Bad w r)
    (p : t≤w) (q : v≤w) (g : 0<w)
    (i : run (pt w r x a) t=run (pt w r x b+1) v)
    (k : run (pt w r y a) t=run (pt w r y b+1) v) : x=y := by
  have f (z) : pt w r z b+1=pt w (r+1) z b := by unfold pt;omega
  rw [f,eval p,eval q,mul_add,mul_add (slope (r+1) w v)] at i k
  by_contra d
  have E : slope r w t=slope (r+1) w v := by
    have z : (slope r w t:ℤ)*(x-y)=(slope (r+1) w v:ℤ)*(x-y) := by
      zify at i k
      linarith only [i,k]
    exact_mod_cast mul_right_cancel₀ (by omega : (x:ℤ)-y≠0) z
  obtain ⟨rfl,o⟩ := unique p q E
  rw [E] at i

  have m := close (x:=r) (y:=r+1) g p (by omega) o
  have n := close (x:=r+1) (y:=r) g p (by omega) o.symm
  rw [E] at m
  rcases lt_trichotomy a b with h1|h1|h1
  · have z := Nat.mul_le_mul_left (slope (r+1) w t) (show a+1≤b by omega)
    rw [mul_add,mul_one] at z
    omega
  · subst b;exact extend p (by omega) o h
  have z := Nat.mul_le_mul_left (slope (r+1) w t) (show b+1≤a by omega)
  rw [mul_add,mul_one] at z
  omega
theorem trim (S A : Finset ℕ) {w r : ℕ} (l : r<2^w) (h : Bad w r)
    (d : 0<w) :
    ∃ U⊆S,S.card≤U.card+fee A w ∧ ∀ x∈U,safe w r A x x := by
  let U := S.filter fun x => safe w r A x x
  let K := A ×ˢ range (w+1)
  let F := fun (p : (ℕ × ℕ) × (ℕ × ℕ)) => S.filter fun x =>
    run (pt w r x p.1.1) p.1.2=run (pt w r x p.2.1+1) p.2.2
  refine ⟨U,filter_subset ..,?_,fun x v => (mem_filter.mp v).2⟩
  have z : S⊆U∪(K ×ˢ K).biUnion F := by
    intro x v
    by_cases e : safe w r A x x
    · exact mem_union_left _ (mem_filter.mpr ⟨v,e⟩)
    unfold safe at e
    push Not at e
    obtain ⟨a,u,b,m,t,g,j,y,q⟩ := e
    exact mem_union_right _ (mem_biUnion.mpr ⟨((a,t),(b,j)),mem_product.mpr
      ⟨mem_product.mpr ⟨u,mem_range.mpr (Nat.lt_succ_of_le g)⟩,
       mem_product.mpr ⟨m,mem_range.mpr (Nat.lt_succ_of_le y)⟩⟩,mem_filter.mpr ⟨v,q⟩⟩)
  apply ((card_le_card z).trans (card_union_le ..)).trans
  apply Nat.add_le_add_left
  apply card_biUnion_le.trans
  rw [show fee A w=(K ×ˢ K).card • (1:ℕ) by simp [K,fee]]
  apply sum_le_card_nsmul
  intro p u
  obtain ⟨a,b⟩ := mem_product.mp u
  obtain ⟨v,g⟩ := mem_product.mp a
  obtain ⟨m,y⟩ := mem_product.mp b
  exact card_le_one.mpr fun x e z q => GuardPackLong.single l h
    (Nat.le_of_lt_succ (mem_range.mp g)) (Nat.le_of_lt_succ (mem_range.mp y))
    d (mem_filter.mp e).2 (mem_filter.mp q).2
theorem control (S A : Finset ℕ) {w r : ℕ} (l : r<2^w) (h : Bad w r)
    (d : 0<w) :
    ∃ U⊆S,S.card≤U.card*(1+4*fee A w)+fee A w ∧ ∀ x∈U, ∀ y∈U,safe w r A x y := by
  obtain ⟨V,s,m,z⟩ := GuardPackLong.trim S A l h d
  let X := fun x => r+2^w*x
  have u : Set.InjOn X V := fun _ _ _ _ a =>
    Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos w) (Nat.add_left_cancel a)
  have e (x) : X x%2^w=r := by unfold X;rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt l]
  obtain ⟨U,t,g,p⟩ := GuardPackRight.protect V A w X (fun a => 2^w*a) u
    (fun i _ j _ => (e i).trans (e j).symm)
  refine ⟨U,t.trans s,m.trans (Nat.add_le_add_right (g.trans_eq ?_) _),?_⟩
  · unfold fee;ring
  intro x v y b
  by_cases q : x=y
  · subst y;exact z x (t v)
  intro a i c j k o n f
  have T := p x v y b q a i c j k o n f 0 (by decide) 1 (by decide)
  simp only [pt,mul_add,← add_assoc]
  exact T
#print axioms GuardPackLong.single
#print axioms GuardPackLong.control
end
end GuardPackLong
