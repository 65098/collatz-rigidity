import RecordAntichainActual
import RecordSplit

/-! The last block of a shortcut word may be truncated at an even target. -/
namespace FloorWord
open Finset UnitWord CrossScale Clock24 Competition.WordClock
noncomputable section

def peak (b t : ℕ) := ∀ j ≤ t, 10*j+19*odds b t ≤ 10*t+19*odds b j

def W (b t : ℕ) := (encode b t).reverse

theorem sum (b t : ℕ) : (W b t).sum = t := by
  rw [W,List.sum_reverse,encodeSum]

theorem recover {b : ℕ} (o : b%2=1) (t : ℕ) :
    endpoint (run b t) (W b t) = b ∧ legal (run b t) (W b t) := by
  unfold W endpoint legal
  rw [List.reverse_reverse]
  exact inverse (forward b t o)

theorem read {z : ℕ} {w : List ℕ} (h : legal z w) :
    run (endpoint z w) w.sum = z ∧ odds (endpoint z w) w.sum = w.length := by
  have t := pathClock (rebuild z w.reverse h)
  rw [List.sum_reverse,List.length_reverse] at t
  exact ⟨t.1,t.2.1⟩

theorem size {b : ℕ} (o : b%2=1) (t : ℕ) :
    (W b t).length = odds b t := by
  have u := (read (recover o t).2).2
  rwa [(recover o t).1,sum,eq_comm] at u

theorem tail {z b : ℕ} {u v : List ℕ} (h : legal z (u++v)) (e : endpoint z (u++v) = b) :
    run b v.sum = endpoint z u ∧ odds b v.sum = v.length := by
  have r := read ((RecordSplit.legal_append ..).mp h).2
  rw [RecordSplit.endpoint_append] at e
  rwa [e] at r

theorem slowWord {b t : ℕ} (o : b%2=1) (p : peak b t) : slow 0 (W b t) := by
  intro j hj
  obtain ⟨e,h⟩ := recover o t
  have eq := List.take_append_drop j (W b t)
  rw [←eq] at h e
  have g := (tail h e).2
  have a := congrArg List.sum eq
  have d := congrArg List.length eq
  rw [List.sum_append,sum] at a
  rw [List.length_append,List.length_take_of_le hj,size o] at d
  have v := p ((W b t).drop j).sum (by omega)
  omega

theorem spec {b t z : ℕ} (o : b%2=1) (e : run b t=z) (p : peak b t) :
    ∃ w, legal z w ∧ endpoint z w=b ∧ w.sum=t ∧ w.length=odds b t ∧ slow 0 w := by
  subst z
  exact ⟨W b t,(recover o t).2,(recover o t).1,sum ..,size o t,slowWord o p⟩

variable {A : Finset ℕ} {t : ℕ → ℕ} {z X : ℕ}

theorem mass (p : ∀ b ∈ A, ∀ c ∈ A, t b < t c → run c (t c - t b) ≠ b)
    (a : ∀ b ∈ A, b%2=1 ∧ b%3≠0 ∧ run b (t b)=z ∧ peak b (t b)) :
    (∑ b ∈ A, factor (odds b (t b)) (t b)) ≤ RecordAntichain.C := by
  let F := fun b => W b (t b)
  have h (b) (hb : b ∈ A) : endpoint z (F b) = b ∧ legal z (F b) := by
    rw [←(a b hb).2.2.1]
    exact recover (a b hb).1 _
  have d : Set.InjOn F A := by
    intro b hb c hc f
    exact (h b hb).1.symm.trans ((congrArg (endpoint z) f).trans (h c hc).1)
  have r : RecordAntichain.free (A.image F) := by
    intro u hu w hw pre
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hu
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hw
    obtain ⟨v,ev⟩ := pre
    obtain ⟨e,g⟩ := h c hc
    rw [←ev] at e g
    have q := (tail g e).1
    rw [(h b hb).1] at q
    have m := congrArg List.sum ev
    rw [List.sum_append,show (F b).sum=t b from sum ..,show (F c).sum=t c from sum ..] at m
    by_cases l : t b < t c
    · exact False.elim (p b hb c hc l (by rwa [show t c-t b=v.sum by omega]))
    rw [show v.sum=0 by omega] at q
    exact congrArg F (show c=b from q).symm
  have u := RecordAntichain.mass (y:=z) r (by
    intro w hw
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hw
    exact ⟨(h b hb).2,slowWord (a b hb).1 (a b hb).2.2.2,by rw [(h b hb).1]; exact (a b hb).2.1⟩)
  rw [sum_image d] at u
  apply le_trans _ u
  apply le_of_eq
  apply sum_congr rfl
  intro b hb
  unfold F
  rw [size (a b hb).1,sum]

theorem point {b j : ℕ} (r : 4≤z) (o : b%2=1) (e : run b j=z) (p : peak b j) :
    (z:ℝ) ≤ 2 * factor (odds b j) j * b := by
  obtain ⟨f,h⟩ := recover o j
  have m := RecordAntichain.tight h (slowWord o p)
  rw [size o,sum,f,e] at m
  linarith only [m,show (4:ℝ) ≤ z by exact_mod_cast r]

theorem card (r : 4 ≤ z) (p : ∀ b ∈ A, ∀ c ∈ A, t b < t c → run c (t c - t b) ≠ b)
    (a : ∀ b ∈ A, b%2=1 ∧ b%3≠0 ∧ run b (t b)=z ∧ peak b (t b))
    (u : ∀ b ∈ A, b<2*X) : (A.card:ℝ) * z ≤ 4*RecordAntichain.C*X := by
  have g := mul_le_mul_of_nonneg_right (mass p a) (by positivity : (0:ℝ) ≤ 4*X)
  rw [sum_mul] at g
  rw [←nsmul_eq_mul,←sum_const]
  refine le_trans ?_ (g.trans_eq (by ring))
  apply sum_le_sum
  intro b hb
  obtain ⟨o,_,e,s⟩ := a b hb
  have m := point r o e s
  have q : (b:ℝ) < 2*X := by exact_mod_cast u b hb
  have d := mul_le_mul_of_nonneg_left q.le (factor_pos (odds b (t b)) (t b)).le
  linarith only [m,d]

#print axioms card
#print axioms spec
#print axioms mass
#print axioms slowWord
end
end FloorWord
