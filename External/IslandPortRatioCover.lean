-- Lean 4.30.0-rc2. One endpoint cover works simultaneously for all gaps q ≤ Q.
import IslandPortRatioMarks
namespace IslandPortRatioCover
open IslandPortRatioWalk IslandPortRatioPhase IslandPortRatioMarks GateTest Finset Classical
noncomputable section
def lift (N s q : ℕ) := (range (2^s*(2*N)+1)).filter fun x => walk s q x∈dirty N
theorem pay (N s q : ℕ) : (lift N s q).card ≤ 152*(marks N).card*2^s := by
  apply le_trans _ (Nat.mul_le_mul_right _ (show (dirty N).card≤152*(marks N).card from
    (size N).trans_eq (mul_comm ..)))
  rw [← card_range (2^s),← card_product]
  apply card_le_card_of_injOn (fun x => (walk s q x,x%2^s))
  · exact fun _ v => mem_product.mpr ⟨(mem_filter.mp v).2,mem_range.mpr (Nat.mod_lt _ (Nat.two_pow_pos _))⟩
  intro x _ y _ e
  exact thin (congrArg Prod.fst e) (congrArg Prod.snd e)
def mask (N s Q : ℕ) :=
  ((range s).biUnion fun i => lift (2^(s-i-1)*N) (i+1) 0) ∪
  ((range (Q+1)).biUnion fun q => lift N s q)
theorem clear {N s Q x : ℕ} (p : 4≤N) (a : 2^s*N≤x) (b : x≤2^s*(2*N))
    (m : x∉mask N s Q) :
    ∀ q≤Q, (Converges x ↔ Converges (walk s q x)) ∧ walk s q x∉dirty N := by
  have h (i : ℕ) (l : i≤s) : Converges x ↔ Converges (x/2^i) := by
    induction i with
    | zero => simp
    | succ i ih =>
      let J := 2^(s-i-1)*N
      have e : 2^(i+1)*J=2^s*N := by unfold J;rw [← mul_assoc,← pow_add,show i+1+(s-i-1)=s by omega]
      have l0 : J≤x/2^(i+1) := (Nat.le_div_iff_mul_le (by positivity)).mpr (by rw [mul_comm,e];exact a)
      have r0 : x≤2^(i+1)*(2*J) := by rw [mul_left_comm,e,mul_left_comm];exact b
      have r : x/2^(i+1)≤2*J := Nat.le_of_mul_le_mul_left ((Nat.mul_div_le ..).trans r0) (by positivity)
      have c : x/2^(i+1)∉dirty J := by
        intro g
        exact m (mem_union_left _ (mem_biUnion.mpr ⟨i,mem_range.mpr l,mem_filter.mpr
          ⟨mem_range.mpr (Nat.lt_succ_of_le r0),by rwa [start]⟩⟩))
      rw [pow_succ,← Nat.div_div_eq_div_mul] at l0 r c ⊢
      exact (ih (by omega)).trans (vertical (by unfold J;positivity) l0 r c)
  have g (q : ℕ) (l : q≤Q) : walk s q x∉dirty N := fun v =>
    m (mem_union_right _ (mem_biUnion.mpr ⟨q,mem_range.mpr (Nat.lt_succ_of_le l),
      mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le b),v⟩⟩))
  intro q l
  refine ⟨?_,g q l⟩
  induction q with
  | zero => rw [start];exact h s le_rfl
  | succ q ih =>
    obtain ⟨v,w⟩ := band (by omega) a b q
    exact (ih (by omega)).trans (localStep (by omega) v w (g q (by omega)) (link s q x))

theorem cover {N s Q x y q : ℕ} (p : 4≤N)
    (a : 2^s*N≤x) (b : x≤2^s*(2*N)) (c : 2^s*N≤y) (d : y≤2^s*(2*N))
    (l : q≤Q) (h : align (walk s q x) (y/2^s)) (f : ¬(Converges x ↔ Converges y)) :
    x∈mask N s Q ∨ y∈mask N s Q := by
  by_contra! m
  obtain ⟨e,r⟩ := clear p a b m.1 q l
  have v := (clear p c d m.2 0 (Nat.zero_le _)).1
  rw [start] at v
  obtain ⟨u,w⟩ := band (by omega) a b q
  have j : N≤y/2^s := (Nat.le_div_iff_mul_le (by positivity)).mpr (by rw [mul_comm];exact c)
  have k : y/2^s≤2*N := Nat.le_of_mul_le_mul_left ((Nat.mul_div_le ..).trans d) (by positivity)
  exact f (e.trans ((endStep u w j k r h).trans v.symm))

theorem card {N s Q A B : ℕ} (_l : 0<B)
    (p : ∀ i≤s, B*(marks (2^i*N)).card≤A*2^i*N) :
    B*(mask N s Q).card ≤ 152*(s+Q+1)*A*(2^s*N) := by
  have e (i j q : ℕ) (h : i+j=s) : B*(lift (2^i*N) j q).card≤152*A*(2^s*N) := by
    apply (Nat.mul_le_mul_left _ (pay ..)).trans
    rw [show B*(152*(marks (2^i*N)).card*2^j)=152*(B*(marks (2^i*N)).card)*2^j by ring]
    apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 152 (p i (by omega)))).trans
    rw [← h,pow_add];exact le_of_eq (by ring)
  apply (Nat.mul_le_mul_left B (card_union_le ..)).trans
  rw [mul_add]
  apply (Nat.add_le_add (Nat.mul_le_mul_left _ card_biUnion_le) (Nat.mul_le_mul_left _ card_biUnion_le)).trans
  rw [mul_sum,mul_sum]
  apply (Nat.add_le_add (sum_le_card_nsmul _ _ _ (fun i t => e (s-i-1) (i+1) 0
    (by have := mem_range.mp t;omega))) (sum_le_card_nsmul _ _ _ (fun q _ =>
      (by simpa using e 0 s q (by omega) : B*(lift N s q).card≤152*A*(2^s*N))))).trans
  rw [card_range,card_range,smul_eq_mul,smul_eq_mul]
  exact le_of_eq (by ring)
#print axioms card
#print axioms cover
end
end IslandPortRatioCover
