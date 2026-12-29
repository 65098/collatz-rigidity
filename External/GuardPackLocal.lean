-- Lean 4.30.0-rc2. Within-row asynchronous exceptions on arbitrary surviving residues.
import GuardPackRight
import MobileTail
import SummitResidue
namespace GuardPackLocal
open Finset Classical CrossScale Clock24 SummitResidue
noncomputable section
def slope (r w t : ℕ) := 3^odds r t*2^(w-t)
theorem unique {r s w t v : ℕ} (a : t≤w) (b : v≤w)
    (e : slope r w t=slope s w v) : t=v ∧ odds r t=odds s v := by
  have q {r s t v} (a : t≤w) (b : v≤w)
      (e : slope r w t=slope s w v) : t≤v := by
    by_contra! l
    have h : 3^odds r t=3^odds s v*2^(t-v) := by
      apply Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos (w-t))
      rw [mul_assoc,← pow_add,show t-v+(w-t)=w-v by omega]
      exact e
    have u : (3^odds r t)%2=1 := by rw [Nat.pow_mod];simp
    rw [h,show t-v=t-v-1+1 by omega,pow_succ,← mul_assoc,Nat.mul_mod_left] at u
    contradiction
  have l := le_antisymm (q a b e) (q b a e.symm)
  subst v
  exact ⟨rfl,Nat.pow_right_injective (by decide : 2≤3)
    (Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos _) e)⟩
theorem extend {r t w : ℕ} (l : t≤w) (p : run r t=run (r+1) t)
    (e : odds r t=odds (r+1) t) : ¬Bad w r := by
  induction w,l using Nat.le_induction with
  | base => exact fun h => h ⟨p,e⟩
  | succ w l ih =>
    have h := not_not.mp (show ¬¬_ from ih)
    exact fun g => g (by simp only [run,odds,h.1,h.2];exact ⟨trivial,trivial⟩)
def pt (w r x a : ℕ) := r+2^w*(x+a)
theorem eval {r w t : ℕ} (h : t≤w) (x a : ℕ) :
    run (pt w r x a) t=run r t+slope r w t*(x+a) := by
  rw [pt,(SourceBranch.shadow h r (x+a)).2,SourceBranch.arm,slope,mul_assoc]
theorem single {w r t v a b x y : ℕ} (l : r<2^w) (h : Bad w r)
    (p : t≤w) (q : v≤w) (g : a=b ∨ a+2^(2*w)<b ∨ b+2^(2*w)<a)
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
  have bound {s : ℕ} (l : s≤2^w) : run s t≤2^(2*w) := by
    rw [two_mul,pow_add]
    exact (MobileTail.rise s t).trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) p) l)
  have m := bound l.le
  have n := bound (show r+1≤2^w by omega)
  have L : 1≤slope (r+1) w t := by unfold slope;exact Nat.succ_le_of_lt (by positivity)
  rcases g with g|g|g
  · subst b;exact extend p (by omega) o h
  · have z := Nat.mul_lt_mul_of_pos_left g L
    rw [mul_add] at z
    have := Nat.le_mul_of_pos_left (2^(2*w)) L
    omega
  have z := Nat.mul_lt_mul_of_pos_left g L
  rw [mul_add] at z
  have := Nat.le_mul_of_pos_left (2^(2*w)) L
  omega
def safe (w r : ℕ) (A : Finset ℕ) (x y : ℕ) := ∀ a∈A, ∀ b∈A, ∀ t≤w, ∀ v≤w,
    run (pt w r x a) t≠run (pt w r y b+1) v
def fee (A : Finset ℕ) (w : ℕ) := (A.card*(w+1))*(A.card*(w+1))
theorem trim (S A : Finset ℕ) {w r : ℕ} (l : r<2^w) (h : Bad w r)
    (d : ∀ a∈A, ∀ b∈A, a=b ∨ a+2^(2*w)<b ∨ b+2^(2*w)<a) :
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
  exact card_le_one.mpr fun x e z q => single l h
    (Nat.le_of_lt_succ (mem_range.mp g)) (Nat.le_of_lt_succ (mem_range.mp y))
    (d _ v _ m) (mem_filter.mp e).2 (mem_filter.mp q).2
theorem control (S A : Finset ℕ) {w r : ℕ} (l : r<2^w) (h : Bad w r)
    (d : ∀ a∈A, ∀ b∈A, a=b ∨ a+2^(2*w)<b ∨ b+2^(2*w)<a) :
    ∃ U⊆S,S.card≤U.card*(1+4*fee A w)+fee A w ∧ ∀ x∈U, ∀ y∈U,safe w r A x y := by
  obtain ⟨V,s,m,z⟩ := trim S A l h d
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
#print axioms single
#print axioms control
end
end GuardPackLocal
