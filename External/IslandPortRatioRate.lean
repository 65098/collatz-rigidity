-- Lean 4.30.0-rc2. O((s+Q+1)/sqrt(h)) relative cover cost.
import IslandPortRatioCover
namespace IslandPortRatioRate
open IslandPortRatioCover IslandPortRatioMarks GateTest OrbitTurn OrbitPower Finset Classical
noncomputable section
def changes (N : ℕ) := (range (2*N)).filter fun x => N≤x ∧ Change x
theorem project (N : ℕ) : (marks N).card ≤ 5*(changes (16*N)).card := by
  let U := fun a => (changes (16*N)).image fun z => z/2^a
  have s : marks N ⊆ (range 5).biUnion U := by
    intro x v
    obtain ⟨b,l,c⟩ := mem_filter.mp v
    have := mem_range.mp b
    have d : ∃ a<5, 16*N≤2^a*x ∧ 2^a*(x+1)≤32*N := by
      by_cases u : x<2*N
      · exact ⟨4,by decide,by omega,by omega⟩
      by_cases g : x<4*N
      · exact ⟨3,by decide,by omega,by omega⟩
      by_cases t : x<8*N
      · exact ⟨2,by decide,by omega,by omega⟩
      by_cases m : x<16*N
      · exact ⟨1,by decide,by omega,by omega⟩
      exact ⟨0,by decide,by omega,by omega⟩
    obtain ⟨a,t,p,r⟩ := d
    obtain ⟨z,g,h,e⟩ := crossing (Nat.mul_le_mul_left (2^a) (Nat.le_succ x))
      (fun k => c ((OrbitAnchor.shift x a).symm.trans (k.trans (OrbitAnchor.shift _ _))))
    change z<2^a*(x+1) at h
    exact mem_biUnion.mpr ⟨a,mem_range.mpr t,mem_image.mpr ⟨z,mem_filter.mpr
      ⟨mem_range.mpr (by omega),by omega,e⟩,le_antisymm
      (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by positivity)).mpr (by rw [mul_comm];exact h)))
      ((Nat.le_div_iff_mul_le (by positivity)).mpr (by rw [mul_comm];exact g))⟩⟩
  exact (card_le_card s).trans (card_biUnion_le.trans
    ((sum_le_card_nsmul _ _ _ (fun _ _ => card_image_le)).trans_eq (by rw [smul_eq_mul,card_range])))
theorem changeBound (N : ℕ) : (changes N).card ≤ 2*shell N+1 := by
  have a := orient N (2*N)
  have b : WordCover.bit (Converges (2*N))≤1 := by unfold WordCover.bit;split <;> omega
  have c : PrimitiveRoots.tally (fun t => N≤t ∧ Change t) (2*N)=(changes N).card :=
    by apply Nat.cast_injective (R:=ℝ);rw [StripLaw.count];congr 2;ext;simp [changes]
  rw [c] at a
  exact a.trans (Nat.add_le_add_left b _)

theorem bound : ∃ A : ℕ, ∀ h : ℕ, (1+h.sqrt)*(marks (2^h)).card≤A*2^h := by
  obtain ⟨C,c,g⟩ := ForestTurnRate.bound
  obtain ⟨m,r⟩ := exists_nat_gt C
  refine ⟨160*m+5,fun h => ?_⟩
  have v := (g (h+4)).trans (div_le_div₀ (c.trans r.le) r.le (by positivity)
    (by exact_mod_cast Nat.add_le_add_left (Nat.sqrt_le_sqrt (Nat.le_add_right h 4)) 1 :
      (1:ℝ)+h.sqrt≤1+((h+4:ℕ).sqrt:ℝ)))
  unfold LeakSeries.term at v
  rw [div_le_div_iff₀ (by positivity) (by positivity),mul_comm,pow_add,pow_add] at v
  have y : (1+h.sqrt)*shell (16*2^h)≤m*(2^h*16) := by
    rw [mul_comm 16];exact_mod_cast v
  have e : 1+h.sqrt≤2^h := by have := Nat.sqrt_le_self h;have := Nat.lt_two_pow_self (n:=h);omega
  apply (Nat.mul_le_mul_left _ ((project _).trans (Nat.mul_le_mul_left _ (changeBound _)))).trans
  nlinarith only [y,e]
theorem total : ∃ C : ℕ, ∀ h s Q : ℕ,
    (1+h.sqrt)*(mask (2^h) s Q).card ≤ C*(s+Q+1)*2^(s+h) := by
  obtain ⟨A,f⟩ := bound
  refine ⟨152*A,fun h s Q => ?_⟩
  rw [pow_add,show 152*A*(s+Q+1)=152*(s+Q+1)*A by ring]
  apply IslandPortRatioCover.card (by omega)
  intro i _
  rw [← pow_add, mul_assoc A,← pow_add]
  exact (Nat.mul_le_mul_right _ (Nat.add_le_add_left (Nat.sqrt_le_sqrt
    (Nat.le_add_left h i)) _)).trans (f _)
#print axioms total
end
end IslandPortRatioRate
