import DeepTriple
namespace TripleWitness
open CrossScale Clock24 LandingLift DeepTriple OddCharge

def first8 (x : Nat) : Nat → Nat
  | 0 => if x≤8 then x else 0
  | i+1 => if x≤8 then x else first8 (T x) i

theorem sound (x i b : Nat) (p : 0<b) (e : first8 x i=b) : Hits 8 x b := by
  induction i generalizing x with
  | zero =>
    rw [first8] at e
    split at e
    · exact ⟨0,e,by omega,by intro;omega⟩
    · omega
  | succ i ih =>
    rw [first8] at e
    split at e
    · exact ⟨0,e,by omega,by intro;omega⟩
    · obtain ⟨j,a,c,h⟩ := ih _ e
      refine ⟨1+j,by rw [shifted];exact a,c,?_⟩
      intro m hm
      cases m with
      | zero => rw [run];omega
      | succ m =>
        rw [Nat.add_comm m 1,shifted]
        exact h m (by omega)

def samples := [9,49,68,71,117,118,119,193,262,266,267]
def test (a : Nat) : Bool :=
  first8 (U 648 a) 160 == 5 && first8 (V 648 a 27 43) 160 == 7 &&
  first8 (R 648 a 89) 160 == 8

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem checked : samples.all test=true := by decide +kernel

theorem examples : samples.Nodup ∧ samples.length=11 ∧
    ∀ a ∈ samples, a<324 ∧ ∀ k, Good 648 a 27 43 89 2 k := by
  refine ⟨by decide,by decide,?_⟩
  intro a ha
  have g : samples.all (fun i => decide (i<324))=true := by decide
  have e := List.all_eq_true.mp checked a ha
  simp only [test,Bool.and_eq_true,beq_iff_eq] at e
  have u : a<324 := of_decide_eq_true (List.all_eq_true.mp g a ha)
  exact ⟨u,liftAll _ _ _ _ _ _ (by omega) (by decide) (by decide) (by decide) (by decide)
    (sound _ _ _ (by decide) e.1.1) (sound _ _ _ (by decide) e.1.2) (sound _ _ _ (by decide) e.2)⟩
#print axioms examples
end TripleWitness
