-- Lean 4.30.0-rc2. Charge original sources, not just their distinct outputs.
import StripFuzzyMass
namespace StripPreSpan
open GuardDualFuture ForestGateFamily ForestGateUniversal StripFuzzySpan
open CrossScale Clock24 OddCharge Finset Classical
noncomputable section
variable {n h x y z d j s : ℕ}

def g (n : ℕ) := height n/200
def K (n : ℕ) := 2^(height n-g n)
def tol (n : ℕ) := 2^(g n-3)
def width (n h : ℕ) := 2^(h+1-(height n-g n)+2)
def Visit (n d j z x : ℕ) :=
  d≤2^g n ∧ (∀ i<d,2^height n≤run x i) ∧ Around z (run x d / 2^j) (tol n)

theorem size (a : 2^128≤n) (p : InBlock h n) :
    10000≤height n ∧ height n≤h ∧ h≤20*height n ∧ 6*h+1≤2^g n := by
  have l : 1000000≤n := by omega
  have b : 1000000≤(n+1)^6 := by
    exact (by omega : 1000000≤n+1).trans (Nat.le_self_pow (by decide : 6≠0) _)
  have v := Nat.pow_le_pow_left (show 100*(n+2)≤101*(n+1) by omega) 6
  rw [mul_pow,mul_pow] at v
  have m := p.1
  have u := p.2
  have w : 6*(n+2)+3≤g n := by
    rw [g,Nat.le_div_iff_mul_le (by decide : 0<200),height,Nat.le_div_iff_mul_le (by decide : 0<10)]
    clear a b v m u
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le l;ring_nf;omega
  have q : 6*h+1≤2^(6*(n+2)+3) := by
    have e := Nat.pow_le_pow_left (Nat.lt_two_pow_self : n+2<2^(n+2)).le 6
    rw [pow_add,pow_mul'];omega
  refine ⟨?_,?_,?_,q.trans (Nat.pow_le_pow_right (by decide) w)⟩ <;> unfold height <;> omega

theorem high (u : Visit n d j z x) : High (K n) x d := by
  intro i t
  apply le_trans _ (u.2.1 i t)
  apply (Nat.mul_le_mul_left _ u.1).trans
  rw [K,← pow_add,Nat.sub_add_cancel (by unfold g;omega : g n≤height n)]

theorem rounded {A B : ℕ} (b : 10000≤height n) (v : 2^(height n-1)≤z)
    (p : Around z (A/2^j) (tol n)) (q : Around z (B/2^j) (tol n)) :
    K n*B≤(K n+1)*A := by
  have r : 2^(height n-1)=4*(K n*tol n) := by
    rw [K,tol,← pow_add,show 4=2^2 by decide,← pow_add]
    congr 1;unfold g;omega
  have t : 0<tol n := Nat.two_pow_pos _
  have y := Nat.le_mul_of_pos_left (tol n) (show 0<K n from Nat.two_pow_pos _)
  have m : K n*(B/2^j+1)≤(K n+1)*(A/2^j) := by
    unfold Around at p q
    have o := Nat.mul_le_mul_left (K n) (show B/2^j+1≤A/2^j+3*tol n by omega)
    linarith only [o, show 3*(K n*tol n)≤A/2^j by omega]
  have l := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos j)).mp (Nat.lt_succ_self (B/2^j))
  apply (Nat.mul_le_mul_left (K n) l.le).trans
  rw [← mul_assoc]; apply (Nat.mul_le_mul_right _ m).trans
  rw [mul_assoc,mul_comm (_/_)];exact Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)

theorem pull {X Y : ℕ} (u : Visit n d j z X) (v : Visit n d j z Y)
    (f : odds X d=odds Y d) (b : 10000≤height n) (t : 2^(height n-1)≤z) :
    K n * Y ≤ K n * X + 3*X := by
  have ord := ordered Y d
  unfold base top at ord
  have l := loss (show 1≤K n from Nat.two_pow_pos _) (high u)
  rw [f] at l
  have c := rounded b t u.2.2 v.2.2
  have e : K n*K n*Y≤(K n+1)*(K n+1)*X := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<3^odds Y d)
    linarith only [Nat.mul_le_mul_left (K n*K n) ord,
      Nat.mul_le_mul_left (K n*2^d) c,Nat.mul_le_mul_left (K n+1) l]
  apply Nat.le_of_mul_le_mul_left _ (show 0<K n from Nat.two_pow_pos _)
  linarith only [e,Nat.le_mul_of_pos_left X (show 0<K n from Nat.two_pow_pos _)]

theorem close (a : 2^128≤n) (p : InBlock h n) (t : 2^(height n-1)≤z)
    {r : ℕ} (b : x+r≤2^(h+1)) (u : Visit n d j z (x+r)) (v : Visit n d j z (y+r))
    (f : odds (x+r) d=odds (y+r) d) : y<x+width n h := by
  obtain ⟨m,l,_⟩ := size a p
  have e : K n*width n h=2^(h+1)*4 := by
    rw [K,width,← pow_add,← add_assoc,Nat.add_sub_of_le (by omega : height n-g n≤h+1),pow_add];rfl
  have h0 := pull u v f m t
  apply Nat.lt_of_mul_lt_mul_left (a:=K n)
  linarith only [h0,b,e,Nat.two_pow_pos (h+1)]
#print axioms size
#print axioms rounded
#print axioms close
end
end StripPreSpan
