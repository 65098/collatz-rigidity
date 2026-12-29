import FloorFar
import FloorNear
import FloorGroup

/-! First-passage counting with no bound on the time of arrival. -/
namespace FloorRestart
open Finset Clock24 CrossScale ChargeLanding Q3ShellCount Classical
noncomputable section
variable {b k h u : ℕ} {E A : Finset ℕ}

def first (k : ℕ) (E : Finset ℕ) (b : ℕ) :=
  ∃ s : ℕ, run b s ∈ E ∧ ∀ j < s, 2^k ≤ run b j

def rapid (z r : ℕ) := ∀ j ≤ r, 10*j ≤ 19*odds z j

theorem peak (b s : ℕ) : ∃ t ≤ s,
    FloorWord.peak b t ∧ rapid (run b t) (s-t) := by
  let f := fun i : ℕ => 10*(i:ℤ)-19*odds b i
  obtain ⟨t,ht,p⟩ := exists_max_image (range (s+1)) f (nonempty_range_iff.mpr (by omega))
  have l := Nat.le_of_lt_succ (mem_range.mp ht)
  refine ⟨t,l,?_,?_⟩
  · intro j hj
    have h := p j (mem_range.mpr (by omega))
    unfold f at h
    omega
  · intro j hj
    have h := p (t+j) (mem_range.mpr (by omega))
    unfold f at h
    rw [splitOdds] at h
    omega

def close (E : Finset ℕ) (u z : ℕ) :=
  ∃ r < u, run z r ∈ E ∧ ∀ j ≤ r, run z r ≤ run z j

def far (k u z : ℕ) :=
  2^k ≤ z ∧ ∃ r ≥ u, run z r < 2^k ∧ rapid z r

theorem cut (l : 0<u) (r : 3≤k) (w : E ⊆ Ico (2^(k-1)) (2^k))
    (a : first k E b) :
    ∃ t, FloorWord.peak b t ∧ 4 ≤ run b t ∧ (close E u (run b t) ∨ far k u (run b t)) := by
  obtain ⟨s,h,g⟩ := a
  obtain ⟨t,m,p,f⟩ := peak b s
  obtain ⟨lo,hi⟩ := mem_Ico.mp (w h)
  have endpt : run (run b t) (s-t) = run b s := by rw [←shifted,Nat.add_sub_of_le m]
  have j : 4 ≤ 2^(k-1) :=
    Nat.pow_le_pow_right (by decide : 0<2) (by omega : 2 ≤ k-1)
  refine ⟨t,p,?_,?_⟩
  · rcases m.eq_or_lt with e|e
    · rw [e];exact j.trans lo
    exact j.trans (lo.trans (hi.le.trans (g t e)))
  by_cases v : s-t<u
  · left
    refine ⟨s-t,v,by rwa [endpt],?_⟩
    intro i a
    rw [endpt,←shifted]
    rcases (show t+i ≤ s by omega).eq_or_lt with e|e
    · rw [e]
    exact hi.le.trans (g _ e)
  exact .inr ⟨g _ (by omega),s-t,by omega,by rwa [endpt],f⟩

theorem sum {Z : Finset ℕ} (m : u≤k) (l : 0<u) (w : E ⊆ Ico (2^(k-1)) (2^k))
    (a : ∀ z ∈ Z, close E u z ∨ far k u z) :
    (∑ z ∈ Z, (1:ℝ)/z) ≤ 2*(u:ℝ)^3*E.card/2^k + ((u:ℝ)+1000)*(999/1000:ℝ)^u := by
  rw [←sum_filter_add_sum_filter_not Z (close E u)]
  apply add_le_add
  · have q : (k-1) < 2^(k-1) := Nat.lt_two_pow_self
    have d (v) (hv : v ∈ E) : u ≤ v ∧ 2^k ≤ 2*v := by
      have e := (mem_Ico.mp (w hv)).1
      have s := Nat.mul_le_mul_left 2 e
      rw [←pow_succ',show k-1+1=k by omega] at s
      exact ⟨by omega,s⟩
    have y := FloorNear.total (U:=Z.filter (close E u)) (by positivity) d
      (fun z hz => (mem_filter.mp hz).2)
    push_cast at y
    exact y
  · apply FloorFar.mass m
    intro z hz
    obtain ⟨e,n⟩ := mem_filter.mp hz
    exact (a z e).resolve_left n

def cost (k u N : ℕ) : ℝ :=
  100*(ShellSharp.rate/2)^u + 32*RecordAntichain.C*u*
    (2*(u:ℝ)^3*N/2^k + ((u:ℝ)+1000)*(999/1000:ℝ)^u)

theorem count (m : u≤k) (l : 0<u) (r : 3≤k) (w : E ⊆ Ico (2^(k-1)) (2^k))
    (a : ∀ b ∈ A, b ∈ box h ∧ b%2=1 ∧ b%3≠0 ∧ first k E b) :
    (A.card : ℝ) ≤ cost k u E.card * 2^h := by
  choose! t p q g using (fun b hb => cut l r w (a b hb).2.2.2)
  let Z := A.image (fun b => run b (t b))
  have z (x) (hx : x ∈ Z) : 4 ≤ x ∧ (close E u x ∨ far k u x) := by
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hx
    exact ⟨q b hb,g b hb⟩
  have e := FloorReturn.total (h:=h) (A:=A) (t:=t) (Z:=Z) l
    (fun x hx => (z x hx).1) (by
      intro b hb
      obtain ⟨v,o,d,_⟩ := a b hb
      exact ⟨v,o,d,mem_image_of_mem _ hb,p b hb⟩)
  have pos := RecordAntichain.C_pos
  exact e.trans (mul_le_mul_of_nonneg_right
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (sum m l w (Z:=Z)
      (fun x hx => (z x hx).2)) (by positivity))) (by positivity))

def hits (h k : ℕ) (E : Finset ℕ) :=
  (box h).filter fun b => b%2=1 ∧ b%3≠0 ∧ first k E b

theorem bound (h : ℕ) (m : u≤k) (l : 0<u) (r : 3≤k) (w : E ⊆ Ico (2^(k-1)) (2^k)) :
    ((hits h k E).card : ℝ)/2^h ≤ cost k u E.card := by
  rw [div_le_iff₀ (by positivity)]
  exact count m l r w (fun _ hb => mem_filter.mp hb)

#print axioms bound
#print axioms count
#print axioms cut
#print axioms sum
#print axioms peak
end
end FloorRestart
