import Q3ShellPrefix
import Q1Retention

/-! Short entrances to a distinguished shortcut orbit. -/
namespace RecordEarly
open Clock24 hiding cut
open CrossScale Q1Retention Finset Q3ShellCount
open scoped Classical

theorem degree (A : Finset ℕ) : A.card ≤ 2 * (A.image T).card := by
  rw [← card_range 2, ←card_product]
  apply card_le_card_of_injOn (fun z => (z%2,T z))
  · intro z hz
    exact mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt z (by decide : 0<2)),mem_image_of_mem _ hz⟩
  intro z _ w _ eq
  obtain ⟨p,t⟩ := Prod.mk.inj eq
  unfold T at t
  split_ifs at t <;> omega

theorem fibres (A : Finset ℕ) (h : ℕ) :
    A.card ≤ 2^h * (A.image (fun z => run z h)).card := by
  induction h with
  | zero => simp [run]
  | succ h ih =>
    have b := Nat.mul_le_mul_left (2^h) (degree (A.image (fun z => run z h)))
    rw [image_image,← mul_assoc,←pow_succ] at b
    exact ih.trans b

theorem height (z t : ℕ) : run z t ≤ 2^t*z := by
  induction t with
  | zero => simp [run]
  | succ t ih =>
    rw [run,pow_succ',mul_assoc,T]
    split <;> omega

noncomputable def spine (x H : ℕ) := (Ico 1 (2^H)).filter fun z => ∃ i, z = run x i

theorem sparse {x : ℕ} (h : Function.Injective (run x)) (H : ℕ) :
    (spine x H).card ≤ 32*2^cut H := by
  apply Q3ShellPrefix.aggregate (x:=id) (fun _ u => mem_Ico.mp (mem_filter.mp u).1)
  intro t _ i hi _ j hj _ ij eq
  obtain ⟨u,e⟩ := (mem_filter.mp hi).2
  obtain ⟨v,f⟩ := (mem_filter.mp hj).2
  simp only [id_eq,e,f,←shifted] at eq
  have : u=v := Nat.add_right_cancel (h eq)
  exact False.elim (ij.ne (e.trans (this ▸ f.symm)))

theorem reachBound {x L h : ℕ} {A : Finset ℕ} (b : A ⊆ box L)
    (e : ∀ z ∈ A, ∃ t ≤ h, ∃ i, run z t = run x i) :
    A.card ≤ 2^h * (spine x (L+h+1)).card := by
  apply (fibres A h).trans
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro y hy
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
  obtain ⟨t,ht,i,u⟩ := e z hz
  obtain ⟨l,r⟩ := mem_Ico.mp (b hz)
  refine mem_filter.mpr ⟨mem_Ico.mpr ⟨?_,?_⟩,?_⟩
  · have positive (d : ℕ) : 0 < run z d := by
      induction d with
      | zero => exact (Nat.two_pow_pos L).trans_le l
      | succ d ih => exact tpos _ ih
    exact positive _
  · rw [show L+h+1=h+(L+1) by omega,pow_add]
    exact (height z h).trans_lt (Nat.mul_lt_mul_of_pos_left r (Nat.two_pow_pos h))
  · refine ⟨i+(h-t),?_⟩
    rw [shifted x i,←u,←shifted,Nat.add_sub_of_le ht]

theorem bound {x L : ℕ} {A : Finset ℕ} (h : Function.Injective (run x)) (b : A ⊆ box L)
    (e : ∀ z ∈ A, ∃ t ≤ L/100, ∃ i, run z t = run x i) :
    A.card ≤ 64 * 2^(9897*L/10000) := by
  refine (reachBound b e).trans ((Nat.mul_le_mul_left _ (sparse h _)).trans ?_)
  rw [mul_left_comm,←pow_add,show 64=32*2 by decide,mul_assoc,←pow_succ']
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_right (by decide)
  unfold cut Q3ParityShell.cut
  omega

theorem odd {x L : ℕ} {A : Finset ℕ} (h : Function.Injective (run x)) (b : A ⊆ box L)
    (e : ∀ z ∈ A, ∃ t ≤ L/100, ∃ i, run z t = S^[i] x) :
    A.card ≤ 64 * 2^(9897*L/10000) := by
  have p : 0<x := by
    by_contra! a
    have : 0=1 := h (by simp [show x=0 by omega,run,T])
    omega
  apply bound h b
  intro z hz
  obtain ⟨t,l,i,u⟩ := e z hz
  obtain ⟨d,_,v⟩ := reach x p i
  exact ⟨t,l,d,u.trans v.symm⟩

theorem before {A B : Finset ℕ} {h : ℕ}
    (e : ∀ z ∈ A, ∃ t < h, run z t ∈ B) :
    A.card ≤ (2^h-1)*B.card := by
  induction h generalizing A with
  | zero =>
    have u : A = ∅ := eq_empty_of_forall_notMem (fun z hz => by
      obtain ⟨t,ht,_⟩ := e z hz
      omega)
    simp [u]
  | succ h ih =>
    have c : ((A \ B).image T).card ≤ (2^h-1)*B.card := by
      apply ih
      intro y hy
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
      obtain ⟨a,b⟩ := mem_sdiff.mp hz
      obtain ⟨t,ht,u⟩ := e z a
      cases t with
      | zero => exact False.elim (b u)
      | succ t =>
        rw [add_comm,shifted] at u
        exact ⟨t,by omega,u⟩
    have n := (degree (A \ B)).trans (Nat.mul_le_mul_left 2 c)
    rw [← mul_assoc] at n
    rw [show 2^(h+1)-1=2*(2^h-1)+1 by rw [pow_succ'];have := Nat.two_pow_pos h;omega,
      add_mul,one_mul,← card_sdiff_add_card_inter A B]
    exact Nat.add_le_add n (card_le_card inter_subset_right)

noncomputable def oddSpine (x H : ℕ) :=
  (Ico 1 (2^H)).filter fun z => ∃ i, z = S^[i] x

theorem oddBefore {x L h : ℕ} {A : Finset ℕ} (b : A ⊆ box L)
    (e : ∀ z ∈ A, ∃ t < h, ∃ i, run z t = S^[i] x) :
    A.card ≤ (2^h-1) * (oddSpine x (L+h+1)).card := by
  apply before
  intro z hz
  obtain ⟨t,ht,i,u⟩ := e z hz
  obtain ⟨l,r⟩ := mem_Ico.mp (b hz)
  refine ⟨t,ht,mem_filter.mpr ⟨mem_Ico.mpr ⟨?_,?_⟩,i,u⟩⟩
  · have positive (d : ℕ) : 0 < run z d := by
      induction d with
      | zero => exact (Nat.two_pow_pos L).trans_le l
      | succ d ih => exact tpos _ ih
    exact positive _
  · rw [show L+h+1=h+(L+1) by omega,pow_add]
    exact ((height z t).trans (Nat.mul_le_mul_right z (Nat.pow_le_pow_right
      (by decide : 0<2) ht.le))).trans_lt (Nat.mul_lt_mul_of_pos_left r (Nat.two_pow_pos h))

#print axioms before
#print axioms oddBefore
#print axioms reachBound
#print axioms sparse
#print axioms bound
#print axioms odd
end RecordEarly
