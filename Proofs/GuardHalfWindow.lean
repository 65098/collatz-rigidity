import GuardHalfCharge

namespace GuardHalfWindow
open CrossScale GuardSwitch

def violation (a b k j : Nat) : Bool :=
  decide (3^(k+2) ∣ 2^(j+2)*b+1 ∧ 2^k*(2^(j+2)*b+1)<3^(k+1)*(a+1))

-- Keep list traversal generic to avoid compiler-generated specialization axioms.
@[noinline, nospecialize] private def rows (xs : List Nat) (f : Nat → List (Nat × Nat)) := xs.flatMap f
@[noinline, nospecialize] private def cols (xs : List Nat) (f : Nat → Nat × Nat) := xs.map f

/-- The search also returns the clocks for a rejected point. -/
def find? (a b : Nat) : Option (Nat × Nat) :=
  (rows (List.range a.log2) fun k =>
    cols (List.range k) fun j => (k,j)).find? fun w => violation a b w.1 w.2

def test (a b : Nat) : Bool := (find? a b).isNone

theorem exactTest {a b : Nat} (hi : a≤b) :
    test a b=true ↔ ∀ k j : Nat, 3^(k+2) ∣ 2^(j+2)*b+1 →
      3^(k+1)*(a+1) ≤ 2^k*(2^(j+2)*b+1) := by
  rw [test,Option.isNone_iff_eq_none,find?,rows,List.find?_eq_none]
  constructor
  · intro h k j p
    apply Nat.le_of_not_gt
    intro bad
    obtain ⟨l,u⟩ := GuardHalfCharge.window hi p bad
    apply h (k,j)
    · exact List.mem_flatMap.mpr ⟨k,List.mem_range.mpr l,
        List.mem_map.mpr ⟨j,List.mem_range.mpr (by omega),rfl⟩⟩
    · exact decide_eq_true ⟨p,bad⟩
  · intro h w _ e
    obtain ⟨p,bad⟩ := of_decide_eq_true e
    exact Nat.not_lt_of_ge (h _ _ p) bad

theorem witness {a b k j : Nat} (h : find? a b=some (k,j)) :
    ∃ y<a, y%3≠0 ∧ run y (k+2+j)=b := by
  unfold find? at h
  have v := List.find?_some h
  change violation a b k j=true at v
  obtain ⟨⟨q,e⟩,bad⟩ := of_decide_eq_true v
  obtain ⟨y,f,u,p⟩ := GuardHalfCharge.half e
  have eq : 2^k*(2^(j+2)*b+1)=3^(k+1)*(y+1) := by
    rw [f,Nat.mul_left_comm (3^(k+1)),e,Nat.pow_succ 3 (k+1),Nat.mul_assoc (3^(k+1))]
  rw [eq] at bad
  exact ⟨y,Nat.lt_of_succ_lt_succ (Nat.lt_of_mul_lt_mul_left bad),u,p⟩

theorem reject {a t k j : Nat} (h : find? a (run a t)=some (k,j)) :
    ¬Check a (max t (k+2+j)) := by
  obtain ⟨y,l,u,p⟩ := witness h
  exact fun c => c y l u _ (Nat.le_max_right _ _) _ (Nat.le_max_left _ _) p

def depth (a t : Nat) := max t ((8*a.log2-1)/5)

theorem bound {a b k j : Nat} (hi : a≤b) (h : find? a b=some (k,j)) :
    k<a.log2 ∧ j<k ∧ k+2+j≤(8*a.log2-1)/5 := by
  unfold find? at h
  have v := List.find?_some h
  change violation a b k j=true at v
  obtain ⟨p,bad⟩ := of_decide_eq_true v
  obtain ⟨l,u⟩ := GuardHalfCharge.window hi p bad
  omega

theorem failure {a t : Nat} (hi : a≤run a t) (h : test a (run a t)=false) :
    ¬Check a (depth a t) := by
  cases e : find? a (run a t) with
  | none => simp [test,e] at h
  | some w =>
    obtain ⟨k,j⟩ := w
    obtain ⟨_,_,l⟩ := bound hi e
    obtain ⟨y,b,u,p⟩ := witness e
    exact fun c => c y b u _ (by unfold depth;omega) _ (by unfold depth;omega) p

/-- One check depth certifies every test through the chosen horizon
at sites still at least as large as the initial root. -/
theorem uniform {a T : Nat} (c : Check a (depth a T)) :
    ∀ t≤T, a≤run a t → test a (run a t)=true := by
  intro t l hi
  cases e : test a (run a t) with
  | true => rfl
  | false =>
    apply False.elim
    apply failure hi e
    intro y b u i p j q
    exact c y b u i (by unfold depth at *;omega) j (by unfold depth at *;omega)

end GuardHalfWindow
