import RecordSplit
import Q3ShellOdd

/-! A bit at position d records an exact sum of legal inverse exponents.
At each inverse step one ternary digit of precision is consumed. The soundness
proof lifts the calculation from small residues to arbitrary target integers. -/
namespace CapClock
def liftBit (y e : ℕ) (f : ℕ → ℕ) : ℕ :=
  let u := 2^e*y
  if u%3 = 1 then f ((u-1)/3) <<< e else 0

def mask : ℕ → ℕ → ℕ
| 0, y => if y%3=0 then 0 else 1
| n+1, y =>
  let f := mask n
  let a := y%(3^(n+2))
  (liftBit a 1 f ||| liftBit a 2 f ||| liftBit a 3 f |||
    liftBit a 4 f ||| liftBit a 5 f ||| liftBit a 6 f)

def ok (y : ℕ) : Bool := y%3 == 0 || ((mask 6 y >>> 19) &&& 31 == 31)

def test (y : ℕ) : ℕ → Bool
| 0 => true
| n+1 => ok (y+n) && test y n


inductive Route : ℕ → ℕ → ℕ → Prop where
  | nil {y : ℕ} : y%3 ≠ 0 → Route y 0 0
  | step {y x e n d : ℕ} : 1 ≤ e → e ≤ 6 → 2^e*y=3*x+1 →
      Route x n d → Route y (n+1) (e+d)

theorem part {n y d : ℕ} (a : (mask (n+1) y).testBit d = true) :
    ∃ e : ℕ, 1 ≤ e ∧ e ≤ 6 ∧
      (liftBit (y%3^(n+2)) e (mask n)).testBit d = true := by
  rw [mask] at a
  simp only [Nat.testBit_or, Bool.or_eq_true] at a
  rcases a with (((((u|u)|u)|u)|u)|u)
  · exact ⟨1,by decide,by decide,u⟩
  · exact ⟨2,by decide,by decide,u⟩
  · exact ⟨3,by decide,by decide,u⟩
  · exact ⟨4,by decide,by decide,u⟩
  · exact ⟨5,by decide,by decide,u⟩
  · exact ⟨6,by decide,by decide,u⟩

theorem sound {n z y d : ℕ} (a : (mask n z).testBit d = true)
    (m : z ≡ y [MOD 3^(n+1)]) : Route y n d := by
  induction n generalizing z y d with
  | zero =>
    change z%3=y%3 at m
    rw [mask,m] at a
    split at a
    · simp at a
    next b =>
      cases d with
      | zero => exact .nil b
      | succ d => simp [Nat.testBit_succ] at a
  | succ n ih =>
    obtain ⟨e,p,q,h⟩ := part a
    let u := 2^e*(z%3^(n+2))
    have l : u ≡ 2^e*y [MOD 3^(n+2)] := Nat.ModEq.mul_left _ ((show z%3^(n+2) ≡ z [MOD 3^(n+2)] from Nat.mod_mod _ _).trans m)
    unfold liftBit at h
    dsimp only at h
    split at h
    · next r =>
      change u%3=1 at r
      have s : u%3 = (2^e*y)%3 := Nat.ModEq.of_dvd (dvd_pow_self 3 (by omega)) l
      rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h
      let x := (2^e*y-1)/3
      have t : 2^e*y=3*x+1 := by unfold x; omega
      rw [←Nat.add_sub_of_le h.1]
      apply Route.step p q t
      apply ih h.2
      apply Nat.ModEq.mul_left_cancel' (by decide : 3≠0)
      change 3*((u-1)/3) ≡ 3*x [MOD 3*3^(n+1)]
      rw [show 3*((u-1)/3) = u-1 by omega,show 3*x=2^e*y-1 by omega,←pow_succ']
      exact Nat.ModEq.sub_right (by omega) (by omega) l
    · simp at h

theorem each {y k : ℕ} (h : test y k = true) {i : ℕ} (a : i < k) : ok (y+i) = true := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [test,Bool.and_eq_true] at h
    by_cases b : i=k
    · rw [b]; exact h.1
    exact ih h.2 (by omega)

theorem block {z y d : ℕ} (h : ok z = true) (u : z%3 ≠ 0) (m : z ≡ y [MOD 3^7])
    (p : 19 ≤ d) (q : d ≤ 23) : Route y 6 d := by
  simp only [ok,Bool.or_eq_true,beq_iff_eq] at h
  have e := congrArg (fun n : ℕ => n.testBit (d-19)) (h.resolve_left u)
  have s : (31:ℕ).testBit (d-19) = true := by interval_cases d <;> decide
  dsimp only at e
  rw [s,Nat.testBit_and,Nat.testBit_shiftRight,Nat.add_sub_of_le p,Bool.and_eq_true] at e
  exact sound e.1 m

theorem route {y d : ℕ} (u : y%3 ≠ 0) (p : 19 ≤ d) (q : d ≤ 23)
    (t : test 0 2187 = true) : Route y 6 d := by
  have h := each t (Nat.mod_lt y (by decide : 0<2187))
  rw [Nat.zero_add] at h
  exact block h (by rw [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 2187)]; exact u)
    (Nat.mod_mod _ _) p q

open UnitWord Competition.WordClock

theorem word {n y d : ℕ} (a : Route y n d) (o : y%2=1) :
    ∃ w : List ℕ, legal y w ∧ w.length = n ∧ w.sum = d ∧
      (∀ e ∈ w, 1 ≤ e ∧ e ≤ 6) ∧ endpoint y w % 3 ≠ 0 ∧ endpoint y w % 2 = 1 := by
  induction a with
  | nil u => exact ⟨[],trivial,rfl,rfl,by simp,u,o⟩
  | @step y x e n d p q r _ ih =>
    have xo : x%2=1 := by
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : e≠0)
      rw [pow_succ',mul_assoc] at r
      omega
    obtain ⟨w,l,m,t,s,u,v⟩ := ih xo
    have b : endpoint y [e] = x := by simp [endpoint,decode,undo,r]
    refine ⟨e::w,?_,by simp [m],by simp [t],?_,?_⟩
    · have h : legal y [e] := by simp [legal,valid,decode,r]; omega
      exact (RecordSplit.legal_append y [e] w).mpr ⟨h, by rw [b]; exact l⟩
    · intro k hk
      rcases List.mem_cons.mp hk with rfl|v
      · exact ⟨p,q⟩
      · exact s k v
    · rw [show e::w = [e] ++ w from rfl,RecordSplit.endpoint_append,b]
      exact ⟨u,v⟩

/- Exhaustive kernel check of bits 19 through 23, inclusive, over a complete period. -/
set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
theorem certificate : test 0 2187 = true := by decide +kernel

theorem six {y d : ℕ} (u : y%3 ≠ 0) (p : 19 ≤ d) (q : d ≤ 23) :
    Route y 6 d := route u p q certificate

theorem exists_word {y d : ℕ} (o : y%2=1) (u : y%3 ≠ 0) (p : 19 ≤ d) (q : d ≤ 23) :
    ∃ w : List ℕ, legal y w ∧ w.length = 6 ∧ w.sum = d ∧
      (∀ e ∈ w, 1 ≤ e ∧ e ≤ 6) ∧ endpoint y w % 3 ≠ 0 ∧ endpoint y w % 2 = 1 :=
  word (six u p q) o

#print axioms certificate
#print axioms six
#print axioms exists_word

open Q1Retention CrossScale Clock24

theorem actual {y d : ℕ} (o : y%2=1) (u : y%3 ≠ 0) (p : 19 ≤ d) (q : d ≤ 23) :
    ∃ x : ℕ, 0 < x ∧ x%2=1 ∧ x%3≠0 ∧ run x d=y ∧ odds x d=6 ∧ S^[6] x=y ∧
      ∃ w : List ℕ, legal y w ∧ w.length = 6 ∧ w.sum = d ∧
        (∀ e ∈ w, 1 ≤ e ∧ e ≤ 6) ∧ endpoint y w=x := by
  obtain ⟨w,l,m,t,s,b,a⟩ := exists_word o u p q
  let x := endpoint y w
  have r : Path x w.reverse y := rebuild y _ l
  obtain ⟨e,f,_⟩ := pathClock r
  rw [List.sum_reverse,t] at e f
  rw [List.length_reverse,m] at f
  have g := Q3ShellOdd.project x d
  rw [e,f,od y o,od x a] at g
  exact ⟨x,by unfold x; omega,a,b,e,f,g.symm,w,l,m,t,s,rfl⟩

#print axioms actual
end CapClock
