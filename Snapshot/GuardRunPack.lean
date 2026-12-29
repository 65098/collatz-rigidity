-- Lean 4.19 and 4.30-rc2. Arithmetic path compression.
import GuardRunBoundary
namespace GuardRunPack
open GuardRunBoundary CrossScale Clock24 PrimitiveRoots GateTest WordCover OddCharge

def put (k n t : Nat) := 2^(n/2^k)*(2*(n%2^k+2^k*t)+1)

theorem oddUnique {a b x y : Nat} (e : 2^a*(2*x+1)=2^b*(2*y+1)) :
    a=b ∧ x=y := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => simp at e;omega
    | succ b => rw [Nat.pow_zero,Nat.one_mul,Nat.pow_succ,Nat.mul_comm (2^b),Nat.mul_assoc] at e;omega
  | succ a ih =>
    cases b with
    | zero => rw [Nat.pow_zero,Nat.one_mul,Nat.pow_succ,Nat.mul_comm (2^a),Nat.mul_assoc] at e;omega
    | succ b =>
      rw [Nat.pow_succ,Nat.pow_succ,Nat.mul_comm (2^a),Nat.mul_comm (2^b),Nat.mul_assoc,
        Nat.mul_assoc 2 (2^b)] at e
      have := ih (b:=b) (by omega)
      omega

theorem inject {k n m t u : Nat} (e : put k n t=put k m u) : n=m ∧ t=u := by
  obtain ⟨a,b⟩ := oddUnique e
  have c := Nat.mod_lt n (Nat.two_pow_pos k)
  have d := Nat.mod_lt m (Nat.two_pow_pos k)
  have f : t=u := by
    by_cases l : t<u
    · have g := Nat.mul_le_mul_left (2^k) (show t+1≤u by omega)
      rw [Nat.mul_add,Nat.mul_one] at g;omega
    by_cases v : u<t
    · have g := Nat.mul_le_mul_left (2^k) (show u+1≤t by omega)
      rw [Nat.mul_add,Nat.mul_one] at g;omega
    omega
  rw [f] at b
  have z := Nat.mod_add_div n (2^k)
  rw [a] at z
  have := Nat.mod_add_div m (2^k)
  exact ⟨by omega,f⟩

theorem size (k n t b : Nat) (l : t<2^b) :
    put k n t < 2^(n/2^k+(k+1+b)) := by
  unfold put
  rw [Nat.pow_add]
  apply Nat.mul_lt_mul_of_pos_left _ (Nat.two_pow_pos _)
  have u := Nat.mul_le_mul_left (2^k) (show t+1≤2^b from l)
  rw [Nat.mul_add,Nat.mul_one] at u
  have := Nat.mod_lt n (Nat.two_pow_pos k)
  rw [show k+1+b=1+(k+b) by omega,Nat.pow_add,Nat.pow_add,Nat.pow_one]
  omega

inductive Code (k : Nat) : Nat → Nat → Nat → Nat → Prop where
 | stop (x) : Code k 0 0 x x
 | step {r h j q b z w : Nat} (e : 2^j*b+1=3^h*q) (p : Code k r w b z) :
    Code k (r+1) (put k h (put k j w)) (2^h*q-1) z

theorem unique {k r w x z y} (a : Code k r w x z) (b : Code k r w y z) : x=y := by
  induction a generalizing y with
  | stop => cases b;rfl
  | @step r h j q v z w e p ih =>
    generalize g : put k h (put k j w)=c at b
    cases b with
    | step f l =>
      obtain ⟨rfl,u⟩ := inject g
      obtain ⟨rfl,rfl⟩ := inject u
      rw [ih l] at e
      have := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0<3)) (e.symm.trans f)
      rw [this]

def bits (k r i : Nat) := i/2^k+2*(k+1)*r

theorem encode (k : Nat) {r x z i} (p : Path r x z i) :
    ∃ w<2^(bits k r i), Code k r w x z := by
  induction p with
  | stop => exact ⟨0,Nat.two_pow_pos _,.stop _⟩
  | @step r h j q b z i e _ ih =>
    obtain ⟨w,l,f⟩ := ih
    refine ⟨_,?_,.step e f⟩
    have v := size k h _ _ (size k j _ _ l)
    apply Nat.lt_of_lt_of_le v
    apply Nat.pow_le_pow_right (by decide)
    have u : h/2^k+j/2^k+i/2^k≤(h+j+i)/2^k := by
      apply (Nat.le_div_iff_mul_le (Nat.two_pow_pos k)).mpr
      rw [Nat.add_mul,Nat.add_mul]
      exact Nat.add_le_add (Nat.add_le_add (Nat.div_mul_le_self _ _) (Nat.div_mul_le_self _ _))
        (Nat.div_mul_le_self _ _)
    unfold bits;rw [Nat.mul_succ (2*(k+1)) r];omega

theorem pad {r x z i R} (p : Path r x z i) (l : r≤R) : Path R x z i := by
  induction l with
  | refl => exact p
  | step _ ih =>
    have e : 2^0*x+1=3^0*(x+1) := by simp
    simpa using Path.step e ih

def Short (R I z x : Nat) := ∃ r≤R, ∃ i≤I, Path r x z i

theorem one (k R I z N : Nat) :
    tally (fun t => Short R I z (t+1)) N ≤ 2^(bits k R I) := by
  apply FloorUnion.cover _ (fun w t => Code k R w (t+1) z)
  · rintro t _ ⟨r,l,i,v,p⟩
    obtain ⟨w,g,c⟩ := encode k (pad p l)
    exact ⟨w,Nat.lt_of_lt_of_le g (Nat.pow_le_pow_right (by decide)
      (Nat.add_le_add_right ((Nat.le_div_iff_mul_le (Nat.two_pow_pos k)).mpr (Nat.le_trans (Nat.div_mul_le_self i _) v)) _)),c⟩
  · intro w _ t _ s _ p q
    exact Nat.succ.inj (unique p q)

def Hit (R I M : Nat) (Z : Nat → Nat) (t : Nat) :=
  ∃ j<M, Short R I (Z j) (t+1)

theorem many (k R I M N : Nat) (Z : Nat → Nat) :
    tally (Hit R I M Z) N ≤ 2^(bits k R I)*M := by
  have a : tally (fun _ => True) M=M := by
    unfold tally
    induction M with
    | zero => rfl
    | succ m ih => rw [bill,ih];simp [bit]
  have g := sumCover (Hit R I M Z) (fun _ => True)
    (fun j t => Short R I (Z j) (t+1)) N M (2^(bits k R I))
    (by rintro t _ ⟨j,l,p⟩;exact ⟨j,l,trivial,p⟩) (fun _ _ _ => one _ _ _ _ _)
  rw [a] at g
  exact g

theorem split (P Q : Nat → Prop) (N : Nat) :
    tally P N≤tally Q N+tally (fun t => P t ∧ ¬Q t) N := by
  classical
  unfold tally
  induction N with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    simp only [bill]
    by_cases p : P n <;> by_cases q : Q n <;> simp [bit,p,q] at * <;> omega

theorem reserve (P : Nat → Prop) (k R I M N C : Nat) (Z : Nat → Nat)
    (lower : N≤(C*tally P (2*N))^2)
    (small : (2*C*(2^(bits k R I)*M))^2<N) :
    N≤(2*C*tally (fun t => P t ∧ ¬Hit R I M Z t) (2*N))^2 := by
  have h := Nat.le_trans (split P (Hit R I M Z) (2*N))
    (Nat.add_le_add_right (many k R I M (2*N) Z) _)
  have w := Nat.mul_le_mul_left C h
  rw [Nat.mul_add] at w
  rw [Nat.mul_assoc] at small ⊢
  have g : 2*(C*(2^(bits k R I)*M))<C*tally P (2*N) :=
    Nat.lt_of_not_ge fun l => Nat.not_lt_of_ge (Nat.le_trans lower
      (Nat.pow_le_pow_left l 2)) small
  exact Nat.le_trans lower (Nat.pow_le_pow_left (by omega) 2)

#print axioms reserve
end GuardRunPack

namespace GuardRunPack
open GuardRunBoundary CrossScale Clock24 PrimitiveRoots GateTest

theorem cap (r D : Nat) : limit r D+6*D≤2^r*(6*D) := by
  induction r generalizing D with
  | zero => simp [limit]
  | succ r ih =>
    have v : nextBits D≤2*D := by unfold nextBits;omega
    have w : 3*D≤2*nextBits D := by unfold nextBits;omega
    have g := ih (nextBits D)
    have f := Nat.mul_le_mul_left (2^r) (show 6*nextBits D≤2*(6*D) by omega)
    rw [limit,Nat.pow_succ,Nat.mul_assoc]
    omega

theorem rate {r h : Nat} (p : 1≤r) (hi : h<128*((r+1)*(r+1))) :
    bits (r+(11+(r+r))) r (limit r (h+2))≤30*(r*r) := by
  have v : r+1≤2^r := by
    clear hi p
    induction r with
    | zero => decide
    | succ n ih => rw [Nat.pow_succ];omega
  have g := Nat.mul_le_mul v v
  have w := cap r (h+2)
  have f : limit r (h+2)<2^(r+(11+(r+r))) := by
    rw [Nat.pow_add,Nat.pow_add,Nat.pow_add,show 2^11=2048 by decide]
    apply Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ _) w)
    apply Nat.mul_lt_mul_of_pos_left _ (Nat.two_pow_pos _)
    have := Nat.two_pow_pos (r+r)
    rw [Nat.pow_add] at this
    omega
  have m := Nat.le_mul_of_pos_left r p
  unfold bits
  rw [Nat.div_eq_of_lt f,Nat.mul_assoc 2,Nat.add_mul,Nat.add_mul,Nat.add_mul,Nat.add_mul]
  omega

def Avoid (R M : Nat) (Z : Nat → Nat) (t : Nat) :=
  ∀ j<M, ∀ r≤R, ∀ i, ¬Path r (t+1) (Z j) i

theorem residual (P : Nat → Prop) {r h M C : Nat} (Z : Nat → Nat)
    (lower : 2^h≤(C*tally P (2*2^h))^2)
    (lo : 128*(r*r)≤h) (p : 1≤r) (hi : h<128*((r+1)*(r+1)))
    (room : 2*C*M≤2^(h/4)) :
    2^h≤(2*C*tally (fun t => P t ∧ Avoid r M Z t) (2*2^h))^2 := by
  let k := r+(11+(r+r))
  let I := limit r (h+2)
  have a : (2*C*(2^(bits k r I)*M))^2<2^h := by
    rw [Nat.mul_left_comm (2*C)]
    have v := Nat.pow_le_pow_left (Nat.mul_le_mul_left (2^(bits k r I)) room) 2
    rw [← Nat.pow_add,← Nat.pow_mul] at v
    apply Nat.lt_of_le_of_lt v
    have g : bits k r I≤30*(r*r) := rate p hi
    have z := Nat.le_mul_of_pos_left r p
    have exp : (bits k r I+h/4)*2<h := by omega
    apply Nat.lt_of_lt_of_le _ (Nat.pow_le_pow_right (by decide : 0<2) exp)
    rw [Nat.pow_succ];have := Nat.two_pow_pos ((bits k r I+h/4)*2);omega
  apply Nat.le_trans (reserve P k r I M _ C Z lower a)
  apply Nat.pow_le_pow_left
  apply Nat.mul_le_mul_left
  unfold tally
  apply HubVariance.mono
  intro t l
  by_cases b : P t ∧ ¬Hit r I M Z t
  · have u : Avoid r M Z t := by
      intro j m s v i e
      have w : t+1<2^(h+2) := by
        rw [Nat.pow_add,show 2^2=4 by decide];have := Nat.two_pow_pos h;omega
      exact b.2 ⟨j,m,s,v,i,bound (pad e v) w (Nat.succ_pos _),e⟩
    simp [WordCover.bit,b,u]
  · simp [WordCover.bit,b]

#print axioms residual
end GuardRunPack
