import Proofs.Competition

namespace Competition.WordClock
open CrossScale Clock24 ChargeLanding OddCharge

-- Chronological exponents. The endpoint after the last block may be even.
inductive Path : Nat → List Nat → Nat → Prop where
  | nil (x) : Path x [] x
  | cons {x e z w a} : x%2=1 → 0<e → 2^e*z=3*x+1 →
      Path z w a → Path x (e::w) a

def scan (x : Nat) (e : Nat) : Nat → List Nat
  | 0 => [e]
  | t+1 => if x%2=0 then scan (T x) (e+1) t else e :: scan (T x) 1 t

def encode (y : Nat) : Nat → List Nat
  | 0 => []
  | t+1 => scan (T y) 1 t

def undo (e z : Nat) := (2^e*z-1)/3

def decode (a : Nat) : List Nat → Nat
  | [] => a
  | e::w => undo e (decode a w)

def valid (a : Nat) : List Nat → Prop
  | [] => True
  | e::w => 0<e ∧ 2^e*decode a w % 3 = 1 ∧ valid a w

theorem inverse {y w a} (h : Path y w a) : decode a w=y ∧ valid a w := by
  induction h with
  | nil => exact ⟨rfl,trivial⟩
  | cons o p eq _ ih =>
    simp only [decode,valid,ih.1,undo,eq]
    exact ⟨by omega,p,by omega,ih.2⟩

theorem rebuild (a w) (h : valid a w) : Path (decode a w) w a := by
  induction w with
  | nil => exact .nil _
  | cons e w ih =>
    rw [valid] at h
    obtain ⟨p,m,v⟩ := h
    have even : 2^e*decode a w % 2 = 0 := by
      cases e with
      | zero => omega
      | succ i => rw [Nat.pow_succ,Nat.mul_right_comm]; omega
    rw [decode]
    unfold undo
    exact .cons (by omega) p (by omega) (ih v)

theorem scanned (t x y e : Nat) (o : y%2=1) (p : 0<e) (eq : 2^e*x=3*y+1) :
    Path y (scan x e t) (run x t) := by
  induction t generalizing x y e with
  | zero => exact .cons o p eq (.nil _)
  | succ t ih =>
    rw [show t+1=1+t by omega,shifted,show run x 1=T x from rfl,
        Nat.add_comm 1 t,scan]
    split
    · rename_i h
      apply ih _ _ _ o (by omega)
      rw [Nat.pow_succ,Nat.mul_assoc,show 2*T x=x by unfold T; rw [if_pos h]; omega,eq]
    · rename_i h
      refine .cons o p eq (ih _ _ _ (by omega) (by decide) ?_)
      simp only [T,if_neg h,Nat.pow_one]; omega

theorem forward (y t : Nat) (h : y%2=1) : Path y (encode y t) (run y t) := by
  cases t with
  | zero => exact .nil _
  | succ t =>
    have eq : run y (t+1) = run (T y) t := by
      rw [Nat.add_comm,shifted]; rfl
    rw [eq,encode]
    apply scanned _ _ _ _ h (by decide)
    simp only [T,if_neg (show y%2≠0 by omega),Nat.pow_one]; omega

theorem evenBlock (i z e t : Nat) :
    scan (2^i*z) e (i+t) = scan z (e+i) t ∧
    run (2^i*z) i=z ∧ odds (2^i*z) i=0 := by
  induction i generalizing e with
  | zero => simp [run,odds]
  | succ i ih =>
    let x := 2^(i+1)*z
    have hx : x=2*(2^i*z) := by unfold x; rw [Nat.pow_succ]; ac_rfl
    have par : x%2=0 := by omega
    have st : run x 1=2^i*z := by
      change T x=_
      unfold T; rw [if_pos par]; omega
    have step : T x=2^i*z := st
    have oc : odds x 1=0 := by simp [odds,run,par]
    obtain ⟨s,r,o⟩ := ih (e+1)
    change scan x e (i+1+t)=_ ∧ run x (i+1)=_ ∧ odds x (i+1)=_
    constructor
    · rw [show i+1+t=i+t+1 by omega,scan,if_pos par,step,s,
        show e+1+i=e+(i+1) by omega]
    · rw [Nat.add_comm i 1,shifted,splitOdds,oc,st,r,o]; simp

theorem pathClock {y w a} (h : Path y w a) :
    run y w.sum=a ∧ odds y w.sum=w.length ∧ encode y w.sum=w := by
  induction h with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | @cons x e z w a o p eq tail ih =>
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt p)
    have step : T x=2^i*z := by
      rw [Nat.pow_succ,Nat.mul_right_comm] at eq
      unfold T; rw [if_neg (by omega)]; omega
    have r : run x 1=2^i*z := step
    have c : odds x 1=1 := by simp [odds,run,o]
    obtain ⟨s,u,v⟩ := evenBlock i z 1 w.sum
    rw [List.sum_cons,Nat.succ_eq_add_one]
    refine ⟨?_,?_,?_⟩
    · rw [shifted,Nat.add_comm i 1,shifted x 1,r,u,ih.1]
    · rw [splitOdds,Nat.add_comm i 1,splitOdds x 1,shifted x 1,c,r,u,v,ih.2.1,
        List.length_cons]; omega
    · rw [show i+1+w.sum=i+w.sum+1 by omega,encode,step,s,Nat.add_comm 1 i]
      cases w with
      | nil => rfl
      | cons j l =>
        have oz : z%2=1 := by cases tail; assumption
        have pos : 0<j := by cases tail; assumption
        obtain ⟨t,ht⟩ := Nat.exists_eq_succ_of_ne_zero
          (show (j::l).sum≠0 by rw [List.sum_cons]; omega)
        have out := ih.2.2
        rw [ht,encode] at out
        rw [ht,scan,if_neg (by omega),out]

theorem scanSum (x e t : Nat) : (scan x e t).sum=e+t := by
  induction t generalizing x e with
  | zero => simp [scan]
  | succ t ih =>
    rw [scan]; split <;> simp only [List.sum_cons,ih] <;> omega

theorem encodeSum (y t : Nat) : (encode y t).sum=t := by
  cases t with
  | zero => rfl
  | succ t => rw [encode,scanSum]; omega

-- The empty word at time zero has the unique formal source a,
-- even if a is even. Positive clocks require an odd starting point.
def Sources (n a t : Nat) :=
  {y : Nat // (t=0 ∨ y%2=1) ∧ run y t=a ∧ odds y t=n}
def Words (n a t : Nat) :=
  {w : List Nat // valid a w ∧ w.length=n ∧ w.sum=t}

variable {n a t : Nat}

theorem sourcePath (y : Sources n a t) : Path y.val (encode y.val t) a := by
  obtain ⟨y,h,r,_⟩ := y
  subst a
  rcases h with h|h
  · subst t; exact .nil _
  · exact forward _ _ h

def toWord (y : Sources n a t) : Words n a t :=
  ⟨encode y.val t,(inverse (sourcePath y)).2,
    (pathClock (sourcePath y)).2.1.symm.trans
      (by rw [encodeSum]; exact y.property.2.2),encodeSum _ _⟩

def toSource (w : Words n a t) : Sources n a t := ⟨decode a w.val, by
  have p := rebuild a w.val w.property.1
  obtain ⟨r,o,_⟩ := pathClock p
  rw [w.property.2.2] at r o
  refine ⟨?_,r,o.trans w.property.2.1⟩
  have first : ∀ {x l b}, Path x l b → l.sum=0 ∨ x%2=1 := by
    intro x l b h
    cases h with
    | nil => exact Or.inl rfl
    | cons h _ _ _ => exact Or.inr h
  exact (first p).imp_left (fun h => w.property.2.2.symm.trans h)⟩

theorem leftInverse (y : Sources n a t) : toSource (toWord y) = y := by
  apply Subtype.ext
  exact (inverse (sourcePath y)).1

theorem rightInverse (w : Words n a t) : toWord (toSource w) = w := by
  apply Subtype.ext
  have h := (pathClock (rebuild a w.val w.property.1)).2.2
  rw [w.property.2.2] at h
  exact h

theorem bijection (n a t : Nat) :
    (∀ x y : Sources n a t, toWord x = toWord y → x=y) ∧
    (∀ w : Words n a t, ∃ y : Sources n a t, toWord y=w) := by
  constructor
  · intro x y h
    rw [← leftInverse x,← leftInverse y,h]
  · exact fun w => ⟨toSource w,rightInverse w⟩

-- Enumerate by source, but characterize the resulting list solely by
-- the backward congruence test, length, clock and source bound.
def enumerate (k a t : Nat) : Nat → List (List Nat)
  | 0 => []
  | Y+1 => if cell (k+1) a t Y=1 then encode Y t :: enumerate k a t Y
           else enumerate k a t Y

theorem cellSpec (k a t y : Nat) :
    cell (k+1) a t y=1 ↔ ∃ w : Words (k+1) a t, decode a w.val=y := by
  constructor
  · intro h
    simp [cell] at h
    let x : Sources (k+1) a t := ⟨y,Or.inr h.1,h.2⟩
    exact ⟨toWord x,(inverse (sourcePath x)).1⟩
  · rintro ⟨w,rfl⟩
    obtain ⟨w,v,l,s⟩ := w
    change cell (k+1) a t (decode a w)=1
    have h := rebuild a w v
    obtain ⟨r,o,_⟩ := pathClock h
    rw [s,l] at o
    rw [s] at r
    have odd : decode a w%2=1 := by
      cases w with
      | nil => simp at l
      | cons => cases h with | cons z _ _ _ => exact z
    simp [cell,odd,r,o]

theorem members (k a t Y : Nat) (w : List Nat) :
    w ∈ enumerate k a t Y ↔
      valid a w ∧ w.length=k+1 ∧ w.sum=t ∧ decode a w<Y := by
  induction Y with
  | zero => simp [enumerate]
  | succ Y ih =>
    rw [enumerate]
    split
    · rename_i h
      obtain ⟨⟨v,p,l,s⟩,e⟩ := (cellSpec _ _ _ _).mp h
      change decode a v=Y at e
      have hv := (pathClock (rebuild a v p)).2.2
      rw [s,e] at hv
      rw [List.mem_cons,hv,ih]
      constructor
      · rintro (rfl|⟨g,i,j,b⟩)
        · exact ⟨p,l,s,by omega⟩
        · exact ⟨g,i,j,by omega⟩
      · rintro ⟨g,i,j,b⟩
        by_cases q : decode a w=Y
        · have hw := (pathClock (rebuild a w g)).2.2
          rw [j,q,hv] at hw
          exact Or.inl hw.symm
        · exact Or.inr ⟨g,i,j,by omega⟩
    · rename_i h
      rw [ih]
      have ne : valid a w → w.length=k+1 → w.sum=t → decode a w≠Y :=
        fun p l s e => h ((cellSpec _ _ _ _).mpr ⟨⟨w,p,l,s⟩,e⟩)
      constructor
      · rintro ⟨p,l,s,b⟩; exact ⟨p,l,s,by omega⟩
      · rintro ⟨p,l,s,b⟩; have := ne p l s; exact ⟨p,l,s,by omega⟩

theorem nodup (k a t Y : Nat) : (enumerate k a t Y).Nodup := by
  induction Y with
  | zero => simp [enumerate]
  | succ Y ih =>
    rw [enumerate]
    split
    · rename_i h
      simp [cell] at h
      have e := (inverse (forward Y t h.1)).1
      rw [h.2.1] at e
      simp [List.nodup_cons,members,e,ih]
    · exact ih

theorem cardinality (k a t Y : Nat) :
    (enumerate k a t Y).length = exactCount Y (k+1) a t := by
  simp only [exactCount,Nat.succ_ne_zero,if_false]
  induction Y with
  | zero => rfl
  | succ Y ih =>
    rw [enumerate,bill]
    split
    · rename_i h; simp [ih,h]
    · rename_i h
      have z : cell (k+1) a t Y=0 := by unfold cell at *; split <;> simp_all
      simp [ih,z]

theorem complete (k a t : Nat) (w : List Nat) :
    w ∈ enumerate k a t (2^t*a+1) ↔
      valid a w ∧ w.length=k+1 ∧ w.sum=t := by
  rw [members]
  constructor
  · exact fun h => ⟨h.1,h.2.1,h.2.2.1⟩
  · rintro ⟨v,l,s⟩
    have b := sourceBound (decode a w) w.sum
    rw [(pathClock (rebuild a w v)).1,s] at b
    exact ⟨v,l,s,Nat.lt_succ_of_le b⟩

-- 3 → 5 → 8 → 4 → 2 → 1. At time 2 the second block is partial.
example : encode 3 2 = [1,1] ∧ decode 8 [1,1] = 3 := by decide
example : encode 3 5 = [1,4] ∧ decode 1 [1,4] = 3 := by decide
example : enumerate 1 8 2 33 = [[1,1]] := by decide
example : ¬ valid 1 [0] := by simp [valid]
example : (toSource (⟨[],trivial,rfl,rfl⟩ : Words 0 8 0)).val = 8 := rfl
end Competition.WordClock
