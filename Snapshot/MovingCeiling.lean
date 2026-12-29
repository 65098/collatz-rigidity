import RecordLists
namespace MovingCeiling
open CrossScale Clock24 ChargeLanding FirstClock SpineShift ClockProgress
open OddCharge FoldShell WordCover
open Classical

def Basin (x z : Nat) := ∃ a u, run z a=run x u
def Late (x N y : Nat) :=
  ∃ d s t, N<t ∧ Fresh x (run y d) s t

theorem bounded (x B : Nat) :
    ∃ U, ∀ z≤B, Basin x z → ∃ a u, u≤U ∧ run z a=run x u := by
  induction B with
  | zero =>
    by_cases h : Basin x 0
    · obtain ⟨a,u,e⟩ := h
      exact ⟨u,fun z h _ => ⟨a,u,by omega,by rwa [show z=0 by omega]⟩⟩
    · exact ⟨0,fun z g p => False.elim (h (by rwa [show 0=z by omega]))⟩
  | succ B ih =>
    obtain ⟨U,p⟩ := ih
    by_cases h : Basin x (B+1)
    · obtain ⟨a,u,e⟩ := h
      refine ⟨U+u,?_⟩
      intro z hz g
      by_cases c : z≤B
      · obtain ⟨b,v,l,r⟩ := p z c g
        exact ⟨b,v,by omega,r⟩
      · exact ⟨a,u,by omega,by rwa [show z=B+1 by omega]⟩
    · refine ⟨U,?_⟩
      intro z hz g
      exact p z (by by_cases c : z=B+1; · exact False.elim (h (c ▸ g))
                    omega) g

theorem suffix {x y d s t : Nat} (p : Fresh x (run y d) s t) (i : Nat) :
    Basin x (run y i) := by
  refine ⟨d+t,t+i,?_⟩
  rw [← shifted,Nat.add_comm i,Nat.add_assoc d t i,shifted y d,shifted,shifted x,p.1.1]

-- The recorded visit may be on either side of the cut or the entry.
theorem ceiling {x y d s t i a u : Nat} (free : Free x)
    (p : Fresh x (run y d) s t) (q : run (run y i) a=run x u) :
    s≤odds x t ∧ odds x t≤t ∧ t≤u ∧ i+a=d+u := by
  have r : run y (d+t)=run x t := by rw [shifted,p.1.1]
  rw [← shifted] at q
  have g := (lock free r q).1
  have eq : i+a=d+u := by omega
  rw [eq,shifted] at q
  have l : t≤u := Nat.le_of_not_lt (fun h => p.2 u h q)
  have b (n : Nat) : odds x n ≤ n := by
    induction n with
    | zero => simp [odds]
    | succ n ih => rw [odds];omega
  have := p.1.2
  exact ⟨by omega,b t,l,eq⟩

def Avoid (B y : Nat) := ∀ i, B<run y i

theorem uniform {x : Nat} (free : Free x) (B : Nat) :
    ∃ U, ∀ y d s t, Fresh x (run y d) s t →
      (U<t ∨ U<s) → Avoid B y := by
  obtain ⟨U,f⟩ := bounded x B
  refine ⟨U,?_⟩
  intro y d s t p h i
  apply Nat.lt_of_not_ge
  intro a
  obtain ⟨b,u,l,r⟩ := f _ a (suffix p i)
  obtain ⟨_,_,_,_⟩ := ceiling free p r
  omega

theorem shell {x : Nat} (free : Free x) (B : Nat) :
    ∃ U, ∀ b N, sum (fun y => bit (Late x U y)) b N ≤
      sum (fun y => bit (Avoid B y)) b N := by
  obtain ⟨U,f⟩ := uniform free B
  refine ⟨U,?_⟩
  intro b N
  apply HubVariance.mono
  intro i _
  by_cases h : Late x U (b+i)
  · obtain ⟨d,s,t,g,p⟩ := h
    have a := f _ d s t p (.inl g)
    simp [bit,a]
    split <;> omega
  · simp [bit,h]

#print axioms ceiling
#print axioms uniform
#print axioms shell
end MovingCeiling
