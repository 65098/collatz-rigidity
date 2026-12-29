import WordCover
namespace ClockLift
open WordCover CrossScale Clock24 ChargeLanding

def Hit (x s b : Nat) := ∃ t, run b t = run x t ∧ odds b t + s = odds x t

theorem delay (v a : Nat) : run (2^v*a) v = a ∧ odds (2^v*a) v = 0 := by
  induction v with
  | zero => simp [odds,run]
  | succ v ih =>
    rw [Nat.pow_succ, Nat.mul_right_comm, Nat.mul_comm _ 2]
    let z := 2^v*a
    have h : run (2*z) 1=z := by simp [run,T]
    have o : odds (2*z) 1=0 := by simp [odds,run]
    rw [Nat.add_comm v, shifted,splitOdds,h,o,Nat.zero_add]
    exact ih

theorem after (x s b v : Nat) : Hit x s b ↔
    ∃ i, run (run b v) i=run (run x v) i ∧
      odds b v + odds (run b v) i + s=odds x v+odds (run x v) i := by
  constructor
  · rintro ⟨t,h,g⟩
    have e := nested h v
    have f : odds b (t+v)+s=odds x (t+v) := by
      rw [splitOdds,splitOdds,h];omega
    rw [Nat.add_comm t v, shifted,shifted] at e
    rw [Nat.add_comm t v, splitOdds,splitOdds] at f
    exact ⟨t,e,f⟩
  · rintro ⟨i,h,g⟩
    refine ⟨v+i,?_,?_⟩
    · rw [shifted,shifted]; exact h
    · rw [splitOdds,splitOdds]; exact g

theorem liftHit (x s b v : Nat) :
    Hit x s b ↔ Hit x (s+odds b v) (2^v*run b v) := by
  rw [after x s b v, after x _ _ v,(delay v (run b v)).1,(delay v (run b v)).2]
  constructor <;> rintro ⟨i,h,g⟩ <;> exact ⟨i,h,by omega⟩

theorem seed (x s p : Nat) (h : odds x p=s) (b : Nat) :
    Hit x s b ↔ ∃ t, EqWord t b (2^p*run x p) := by
  rw [after x s b p]
  have D := delay p (run x p)
  constructor
  · rintro ⟨i,e,g⟩
    refine ⟨p+i,?_,?_⟩
    · rw [shifted,shifted,D.1];exact e
    · rw [splitOdds,splitOdds,D.1,D.2];omega
  · rintro ⟨t,w⟩
    have z := extend w (show t≤p+t by omega)
    obtain ⟨e,g⟩ := z
    rw [shifted,shifted,D.1] at e
    rw [splitOdds,splitOdds,D.1,D.2] at g
    exact ⟨t,e,by omega⟩
#print axioms liftHit
#print axioms seed
end ClockLift
