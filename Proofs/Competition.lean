import TripleAverage

namespace Competition
open CrossScale Clock24 OddCharge ChargeLanding TripleAverage

-- Positive exponent words represented by their odd source and shortcut clock.
-- The endpoint need not be odd. Y is an exclusive source cutoff.
def cell (n a t y : Nat) : Nat :=
  if y%2=1 ∧ run y t=a ∧ odds y t=n then 1 else 0

def exactCount (Y n a t : Nat) :=
  if n=0 then (if t=0 then 1 else 0) else bill (cell n a t) Y

def budget (Y n a L : Nat) := bill (exactCount Y n a) (L+1)

theorem sumEq {f g : Nat → Nat} {N : Nat} (h : ∀ i<N, f i = g i) :
    bill f N = bill g N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [bill,bill,ih (fun i p => h i (by omega)),h N (by omega)]

theorem empty (N : Nat) : bill (fun _ => 0) N = 0 := by
  induction N <;> simp_all [bill]

theorem single (N j : Nat) (f : Nat → Nat) :
    bill (fun i => if i=j then f i else 0) N = if j<N then f j else 0 := by
  induction N with
  | zero => simp [bill]
  | succ N ih =>
    rw [bill,ih]
    by_cases h : N=j
    · subst j; simp
    · repeat' first | omega | split

theorem sourceBound (y t : Nat) : y ≤ 2^t * run y t := by
  have h := ordered y t
  exact Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))) h

theorem stable (Y Z n a t : Nat) (h : 2^t*a < Y) (g : 2^t*a < Z) :
    exactCount Y n a t = exactCount Z n a t := by
  have aux (M : Nat) (p : 2^t*a < M) :
      bill (cell n a t) M = bill (cell n a t) (2^t*a+1) := by
    induction M with
    | zero => omega
    | succ i ih =>
      by_cases q : i=2^t*a
      · rw [q]
      have ne : run i t ≠ a := by
        intro e
        have u := sourceBound i t
        rw [e] at u
        omega
      rw [bill,ih (by omega)]
      simp [cell,ne]
  unfold exactCount
  rw [aux Y h,aux Z g]

theorem firstOdd (y t : Nat) (h : y%2=1) : 0 < odds y (t+1) := by
  induction t with
  | zero => simp [odds,run,h]
  | succ i ih => rw [odds]; omega

theorem zeroTime (Y n a : Nat) : exactCount Y (n+1) a 0 = 0 := by
  have h : cell (n+1) a 0 = fun _ => 0 := by funext i; simp [cell,odds]
  simp [exactCount,h,empty]

theorem budgetZero (Y a L : Nat) : budget Y 0 a L = 1 := by
  induction L with
  | zero => rfl
  | succ i ih => unfold budget at *; rw [bill,ih]; simp [exactCount]

def prev (a : Nat) := (2*a-1)/3

theorem lastStep (Y n a t : Nat) (cap : 2^(t+1)*a < Y) :
    exactCount Y (n+1) a (t+1) =
    exactCount Y (n+1) (2*a) t +
      (if a%3=2 then exactCount Y n (prev a) t else 0) := by
  let g := fun y => if a%3=2 then cell n (prev a) t y else 0
  have eq : bill (cell (n+1) a (t+1)) Y =
      bill (cell (n+1) (2*a) t) Y + bill g Y := by
    rw [← TripleAverage.add]
    apply sumEq
    intro y _
    simp only [g,cell,run,odds,T,prev]
    repeat' first | omega | split
  simp only [exactCount,Nat.succ_ne_zero,if_false,eq]
  split
  · rename_i ha
    simp only [g,ha,if_true]
    split
    · rename_i hn
      subst n
      cases t with
      | zero =>
        have h : prev a % 2 = 1 := by unfold prev; omega
        have p : prev a < Y := by simp at cap; unfold prev; omega
        have f : cell 0 (prev a) 0 = fun i => if i=prev a then 1 else 0 := by
          funext i
          simp [cell,run,odds]
          repeat' first | omega | split
        rw [f,single Y (prev a) (fun _ => 1)]
        simp [p]
      | succ t =>
        have f : cell 0 (prev a) (t+1) = fun _ => 0 := by
          funext y
          unfold cell
          split
          · rename_i h; have := firstOdd y t h.1; omega
          · rfl
        rw [f,empty]; simp
    · rfl
  · rename_i ha; simp [g,ha,empty]


-- Peeling one halving at a time unrolls the sum over positive last exponents.
theorem budgetStep (Y n a L : Nat) (cap : 2^(L+1)*a < Y) :
    budget Y (n+1) a (L+1) =
    budget Y (n+1) (2*a) L +
      (if a%3=2 then budget Y n (prev a) L else 0) := by
  induction L with
  | zero =>
    unfold budget
    simp only [bill, zeroTime, lastStep Y n a 0 cap, Nat.zero_add]
  | succ L ih =>
    have lower : 2^(L+1)*a < Y := by
      rw [Nat.pow_succ,Nat.mul_right_comm] at cap
      omega
    unfold budget at *
    rw [bill,ih lower,lastStep Y n a (L+1) cap]
    simp only [bill]
    split <;> omega

-- Keep the exact forward clock in both descriptions, including a partial
-- final division at the cut. p is the time of the penultimate main odd state.
def ok (k a p z E s b : Nat) : Prop :=
  0 < b ∧ b%3 ≠ 0 ∧ run b E = a ∧ s + odds b E = k ∧ run b p ≠ z

instance (k a p z E s b : Nat) : Decidable (ok k a p z E s b) := by
  unfold ok; infer_instance

def rivals (k a p z E d y : Nat) : Nat :=
  if y%2=1 ∧ run y (d+E)=a ∧ odds y (d+E)=k ∧ run y (d+p)≠z then 1 else 0

theorem unitCut (y d : Nat) (h : y%2=1) :
    0 < run y (d+1) ∧ run y (d+1)%3 ≠ 0 := by
  induction d with
  | zero => simp only [run,T,if_neg (show y%2≠0 by omega)]; omega
  | succ d ih => rw [run]; unfold T; split <;> omega

def bucket (k a p z E d y s b : Nat) :=
  if ok k a p z E s b then cell s b d y else 0

theorem row (k a p z E d y B : Nat) (pos : 0<d) (cap : 2^E*a<B) :
    rivals k a p z E d y =
    bill (fun i => bill (bucket k a p z E d y (i+1)) B) k := by
  let f := fun i b => if ok k a p z E (i+1) b ∧ y%2=1 then 1 else 0
  have eq : ∀ i, bucket k a p z E d y (i+1) =
      fun b => if b=run y d then (if i+1=odds y d then f i b else 0) else 0 := by
    intro i; funext b
    unfold bucket cell f
    by_cases e : b=run y d
    · subst b; by_cases h : ok k a p z E (i+1) (run y d) <;> simp [h] <;> repeat' first | omega | split
    · simp [e,Ne.symm e]
  simp only [eq,single]
  by_cases odd : y%2=1
  · obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
    have h := firstOdd y t odd
    have u := unitCut y t odd
    have g := sourceBound (run y (t+1)) E
    by_cases b : run y (t+1)<B
    · simp only [b,if_true]
      have e : ∀ i : Nat, i+1=odds y (t+1) ↔ i=odds y (t+1)-1 := by intro i; omega
      simp only [e,single]
      unfold rivals
      simp only [shifted y (t+1),splitOdds y (t+1),f,ok,odd,u.1,u.2,
        Nat.sub_add_cancel h,Nat.succ_eq_add_one,true_and,and_true]
      repeat' first | omega | split
    · have ne : run (run y (t+1)) E ≠ a := by intro e; rw [e] at g; omega
      simp [rivals,shifted y (t+1),ne,b,empty]
  · simp [rivals,odd,f,empty]

theorem doubleCount (Y k a p z E d B : Nat) (pos : 0<d) (cap : 2^E*a<B) :
    bill (rivals k a p z E d) Y =
    bill (fun i => bill (fun b => if ok k a p z E (i+1) b
      then exactCount Y (i+1) b d else 0) B) k := by
  have h : rivals k a p z E d =
      fun y => bill (fun i => bill (bucket k a p z E d y (i+1)) B) k :=
    funext (fun y => row k a p z E d y B pos cap)
  rw [h,swap (fun y i => bill (bucket k a p z E d y (i+1)) B)]
  apply sumEq
  intro i _
  rw [swap (fun y => bucket k a p z E d y (i+1))]
  apply sumEq
  intro b _
  by_cases e : ok k a p z E (i+1) b <;> simp [bucket,e,exactCount,empty]

-- A complete finite rectangle, with no externally supplied cutoff assumption.
theorem full (k a p z E d : Nat) (pos : 0<d) :
    let B := 2^E*a+1
    let Y := 2^d*B+1
    bill (rivals k a p z E d) Y =
    bill (fun i => bill (fun b => if ok k a p z E (i+1) b
      then exactCount (2^d*b+1) (i+1) b d else 0) B) k := by
  intro B Y
  rw [doubleCount Y k a p z E d B pos (by unfold B; omega)]
  apply sumEq
  intro i _
  apply sumEq
  intro b hb
  have lt : 2^d*b < Y := Nat.lt_succ_of_le (Nat.mul_le_mul_left _ (Nat.le_of_lt hb))
  rw [stable Y (2^d*b+1) (i+1) b d lt (by omega)]

theorem difference (Y n a t : Nat) :
    budget Y n a (t+1) - budget Y n a t = exactCount Y n a (t+1) := by
  unfold budget
  rw [bill]; omega

-- Removing the main last segment is exact for any positive last exponent.
theorem excludeLast (Y n a p z e d : Nat)
    (endpt : run z e = a) (count : odds z e = 1)
    (hz : z%2=1) (cap : z < Y) :
    bill (rivals (n+1) a p z (p+e) d) Y + exactCount Y n z (d+p) =
      exactCount Y (n+1) a (d+(p+e)) := by
  have bySource (y : Nat) :
      rivals (n+1) a p z (p+e) d y + cell n z (d+p) y =
      cell (n+1) a (d+(p+e)) y := by
    unfold rivals cell
    rw [← Nat.add_assoc, shifted y (d+p), splitOdds y (d+p)]
    by_cases h : run y (d+p)=z
    · simp [h,endpt,count]
    · simp [h]
  have eq : bill (rivals (n+1) a p z (p+e) d) Y + bill (cell n z (d+p)) Y =
      bill (cell (n+1) a (d+(p+e))) Y := by
    rw [← TripleAverage.add]
    exact sumEq (fun y _ => bySource y)
  simp only [exactCount,Nat.succ_ne_zero,if_false]
  split
  · rename_i hn
    subst n
    by_cases h : d+p=0
    · have f : cell 0 z (d+p) = fun i => if i=z then 1 else 0 := by
        funext i; simp [h,cell,run,odds]; repeat' first | omega | split
      rw [f,single Y z (fun _ => 1),if_pos cap] at eq
      simpa [h] using eq
    · have f : cell 0 z (d+p) = fun _ => 0 := by
        funext y
        obtain ⟨t,ht⟩ := Nat.exists_eq_succ_of_ne_zero h
        unfold cell
        split
        · rename_i g
          have u := firstOdd y t g.1
          rw [ht] at g
          exact False.elim ((Nat.ne_of_gt u) g.2.2)
        · rfl
      rw [f,empty] at eq
      simpa only [if_neg h, Nat.add_zero] using eq
  · exact eq

theorem accumulate (Y k a p z E L B : Nat) (cap : 2^E*a<B) :
    bill (fun j => bill (rivals k a p z E (j+1)) Y) L =
    bill (fun i => bill (fun b => if ok k a p z E (i+1) b
      then budget Y (i+1) b L else 0) B) k := by
  induction L with
  | zero =>
    simp [bill,budget,zeroTime,empty]
  | succ L ih =>
    rw [bill,ih,doubleCount Y k a p z E (L+1) B (by omega) cap,← TripleAverage.add]
    apply sumEq
    intro i _
    rw [← TripleAverage.add]
    apply sumEq
    intro b _
    unfold budget
    simp only [bill]; split <;> omega

theorem short (Y n a p z e d t : Nat)
    (hz : z%2=1) (main : 3*z+1=2^e*a) (hs : e=1 ∨ e=2)
    (clock : d+(p+e)=t+2) (cap : 2^(t+2)*a < Y) :
    bill (rivals (n+1) a p z (p+e) d) Y = exactCount Y (n+1) (4*a) t := by
  have h : run z e = a ∧ odds z e = 1 ∧ z < Y := by
    have ha : 4*a < Y := by
      rw [Nat.pow_add, Nat.mul_assoc] at cap
      have u := Nat.le_mul_of_pos_left (2^2*a) (show 0<2^t from Nat.pow_pos (by decide))
      omega
    rcases hs with rfl|rfl
    · change 3*z+1=2*a at main
      simp [run,odds,T,hz]; omega
    · change 3*z+1=4*a at main
      have g : (3*z+1)/2=2*a := by omega
      simp [run,odds,T,hz,g]; omega
  have b := excludeLast Y n a p z e d h.1 h.2.1 hz h.2.2
  have cap2 : 2^(t+1)*(2*a)<Y := by
    rw [Nat.pow_succ 2 (t+1),Nat.mul_assoc] at cap
    exact cap
  rw [clock,lastStep Y n a (t+1) cap,lastStep Y n (2*a) t cap2,
      show 2*(2*a)=4*a by omega] at b
  rcases hs with rfl|rfl
  · simp only [Nat.pow_one] at main
    rw [show d+p=t+1 by omega, if_neg (show ¬(2*a)%3=2 by omega),
        if_pos (show a%3=2 by omega),show prev a=z by unfold prev; omega] at b
    omega
  · change 3*z+1=4*a at main
    rw [show d+p=t by omega, if_pos (show (2*a)%3=2 by omega),
        if_neg (show ¬a%3=2 by omega),show prev (2*a)=z by unfold prev; omega] at b
    omega

-- E=p+e≥2. The offset h=E-2 avoids truncated subtraction at E=1.
theorem shortBudget (Y n a p z e h L B : Nat)
    (hz : z%2=1) (main : 3*z+1=2^e*a) (hs : e=1 ∨ e=2)
    (clock : p+e=h+2) (cap : 2^(L+(p+e))*a < Y) (cut : 2^(p+e)*a<B) :
    budget Y (n+1) (4*a) (h+L) - budget Y (n+1) (4*a) h =
    bill (fun i => bill (fun b => if ok (n+1) a p z (p+e) (i+1) b
      then budget Y (i+1) b L else 0) B) (n+1) := by
  rw [← accumulate Y (n+1) a p z (p+e) L B cut]
  suffices eq : budget Y (n+1) (4*a) (h+L) =
      budget Y (n+1) (4*a) h + bill (fun j => bill (rivals (n+1) a p z (p+e) (j+1)) Y) L by omega
  induction L with
  | zero => simp [bill]
  | succ L ih =>
    have small : 2^(L+(p+e))*a < Y := by
      rw [show L+1+(p+e)=L+(p+e)+1 by omega,Nat.pow_succ,Nat.mul_right_comm] at cap
      omega
    have bound : 2^(h+L+1+2)*a < Y := by
      rw [show h+L+1+2=L+1+(p+e) by omega]; exact cap
    have step := short Y n a p z e (L+1) (h+L+1) hz main hs (by omega) bound
    have u : budget Y (n+1) (4*a) (h+(L+1)) =
        budget Y (n+1) (4*a) (h+L) + exactCount Y (n+1) (4*a) (h+L+1) := rfl
    rw [u,ih small,bill,step,Nat.add_assoc]

-- Explicit finite sum over f=i+1. The current target is 2^i*a.
theorem lastExponent (Y n a L : Nat) (cap : 2^L*a < Y) :
    budget Y (n+1) a L =
    bill (fun i => if (2^i*a)%3=2 then
      budget Y n (prev (2^i*a)) (L-(i+1)) else 0) L := by
  induction L generalizing a with
  | zero => simp [budget,bill,zeroTime]
  | succ L ih =>
    have shift (f : Nat → Nat) (m : Nat) :
        bill f (m+1) = bill (fun i => f (i+1)) m + f 0 := by
      induction m with
      | zero => simp [bill]
      | succ m hm =>
        change bill f (m+1) + f (m+1) = _ + _
        rw [hm]; simp only [bill]
        omega
    have b : 2^L*(2*a)<Y := by rw [Nat.pow_succ,Nat.mul_assoc] at cap; exact cap
    rw [budgetStep Y n a L cap,ih _ b,shift]
    simp only [Nat.pow_succ,Nat.mul_assoc,Nat.pow_zero,Nat.one_mul,Nat.succ_sub_succ_eq_sub,Nat.sub_zero]

-- E=1: the lower budget would be -1, hence the entire first term survives.
theorem firstBudget (Y n a z L B : Nat) (hz : z%2=1) (main : 3*z+1=2*a)
    (cap : 2^(L+2)*a<Y) (cut : 2*a<B) :
    budget Y (n+1) (4*a) L =
    bill (fun i => bill (fun b => if ok (n+1) a 0 z 1 (i+1) b
      then budget Y (i+1) b (L+1) else 0) B) (n+1) := by
  rw [← accumulate Y (n+1) a 0 z 1 (L+1) B (by simpa)]
  apply sumEq
  intro j hj
  symm
  apply short Y n a 0 z 1 (j+1) j hz main (Or.inl rfl) (by omega)
  apply Nat.lt_of_le_of_lt _ cap
  exact Nat.mul_le_mul_right a (Nat.pow_le_pow_right (by decide) (by omega))

end Competition
