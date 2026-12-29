import ClockLift
namespace FirstClock
open CrossScale Clock24 ChargeLanding ClockLift

def AtTime (x b s t : Nat) :=
  run b t = run x t ∧ odds b t+s=odds x t

def Fresh (x b s t : Nat) := AtTime x b s t ∧ ∀ i<t, run b i ≠ run x i

theorem lastTest (x b s t : Nat) :
    Fresh x b s (t+1) ↔ AtTime x b s (t+1) ∧ run b t ≠ run x t := by
  constructor
  · exact fun p => ⟨p.1,p.2 t (by omega)⟩
  rintro ⟨h,g⟩
  refine ⟨h,fun i hi e => g ?_⟩
  have a := nested e (t-i)
  rwa [Nat.add_sub_of_le (show i≤t by omega)] at a

theorem translate (x b s t v : Nat) (h : v < t) :
    Fresh x b s t ↔ Fresh x (2^v*run b v) (s+odds b v) t := by
  obtain ⟨k,rfl⟩ : ∃ k, t=v+k+1 := ⟨t-v-1,by omega⟩
  rw [lastTest,lastTest]
  unfold AtTime
  rw [Nat.add_assoc v k 1,shifted,shifted (2^v*run b v),splitOdds,
      splitOdds (2^v*run b v),shifted b v k,shifted (2^v*run b v) v k,
      (delay v (run b v)).1,(delay v (run b v)).2]
  simp [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]

theorem clock (x b c s r t u i j : Nat)
    (free : ∀ k l,run x k=run x l → k=l)
    (p : Fresh x b s t) (q : Fresh x c r u)
    (a : run b i=run c j) : i=j := by
  have e : run b (i+(t+u))=run c (j+(t+u)) := by rw [shifted,shifted c,a]
  have l : run b (i+(t+u))=run x (i+(t+u)) := by
    rw [show i+(t+u)=t+(i+u) by omega]; exact nested p.1.1 _
  have m : run c (j+(t+u))=run x (j+(t+u)) := by
    rw [show j+(t+u)=u+(j+t) by omega]; exact nested q.1.1 _
  have := free _ _ (l.symm.trans (e.trans m))
  omega

theorem ordered (x b c s r t u i : Nat) (p : Fresh x b s t) (q : Fresh x c r u)
    (h : t<u) (e : run b i=run c i) : u ≤ i := by
  by_cases a : t≤i
  · apply Nat.le_of_not_lt
    intro g
    apply q.2 i (by omega)
    rw [← e,← Nat.add_sub_of_le a]
    exact nested p.1.1 _
  have k := nested e (t-i)
  rw [Nat.add_sub_of_le (by omega : i≤t)] at k
  exact False.elim (q.2 t h (k.symm.trans p.1.1))

#print axioms translate
#print axioms clock
#print axioms ordered
end FirstClock
