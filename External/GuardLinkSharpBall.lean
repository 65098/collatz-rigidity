-- Lean 4.30.0-rc2. Count near agree to any parity sequence.
import GuardLinkLastAll
import ForestSharpGroups
namespace GuardLinkSharpBall
open Clock24 CrossScale Finset ForestGateFamily GuardPackShape
def agree (f : ℕ → ℕ) (x d : ℕ) :=
  ((range d).filter (fun i => run x i%2=f i)).card

theorem recur (f : ℕ → ℕ) (x d : ℕ) :
    agree f x (d+1)=agree f x d + if run x d%2=f d then 1 else 0 := by
  unfold agree
  rw [range_add_one,filter_insert]
  have h : d∉(range d).filter (fun i => run x i%2=f i) := by simp
  split <;>simp [h]

theorem same (f : ℕ → ℕ) (x d : ℕ) : agree f (x+2^d) d=agree f x d := by
  apply congrArg Finset.card
  apply filter_congr
  intro i I
  have e : i≤d := (mem_range.mp I).le
  have w := (DeepFork.shadow x (2^(d-i)) i).2
  rw [←pow_add,Nat.add_sub_of_le e] at w
  have v : 2∣2^(d-i) := Nat.pow_dvd_pow 2 (show 1≤d-i by have := mem_range.mp I;omega)
  obtain ⟨k,h⟩ := v
  rw [w,h,←mul_assoc,mul_comm _ 2,mul_assoc,Nat.add_mul_mod_self_left]

theorem step (f : ℕ → ℕ) (x d : ℕ) :
    65536^agree f x (d+1)+65536^agree f (2^d+x) (d+1)≤65537*65536^agree f x d := by
  have h := DeepFork.shadow x 1 d
  simp only [mul_one] at h
  obtain ⟨k,e⟩ := (show Odd (3:ℕ) from ⟨1,rfl⟩).pow (n:=odds x d)
  have ne : run x d%2≠run (x+2^d) d%2 := by rw [h.2];omega
  rw [add_comm (2^d),recur,recur,same]
  split_ifs <;>simp only [add_zero,pow_succ] <;>omega

theorem mass (f : ℕ → ℕ) (d : ℕ) :
    ∑ x∈range (2^d), 65536^agree f x d ≤ 65537^d := by
  induction d with
  | zero => simp [agree]
  | succ d ih =>
    rw [pow_succ 2,mul_two,sum_range_add,←sum_add_distrib,pow_succ' 65537]
    apply le_trans _ (Nat.mul_le_mul_left _ ih)
    rw [mul_sum]
    exact sum_le_sum fun x _ => step f x d


def start (n : ℕ) := 199*height n/200
def len (n : ℕ) := height n-start n
def gap (n : ℕ) := height n/10000000
theorem bern (N i : ℕ) (l : i≤N) : (N+1)^i*(N-i)≤N^i*N := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h := ih (by omega)
    rw [pow_succ,pow_succ]
    have e : (N+1)*(N-(i+1))≤N*(N-i) := by
      have t : N-i=N-(i+1)+1 := by omega
      rw [t];linarith only [Nat.sub_le N (i+1)]
    linarith only [Nat.mul_le_mul_left ((N+1)^i) e,Nat.mul_le_mul_left N h]
theorem half (i : ℕ) (p : 0 < i) : (2*i+1)^i ≤ (2*i)^i*2 := by
  have h := bern (2*i) i (by omega)
  rw [show 2*i-i=i by omega,←mul_assoc _ 2 i] at h
  exact Nat.le_of_mul_le_mul_right h p
theorem weight : (65537:ℕ)^32768≤2^(16*32768+1) := by
  rw [pow_succ 2 (16*32768),pow_mul 2 16,show (2:ℕ)^16=65536 by decide]
  have u := half 32768 (by decide)
  rw [show (2:ℕ)*32768+1=65537 by decide,show (2:ℕ)*32768=65536 by decide] at u
  exact u
theorem price {n : ℕ} (a : 2^128≤n) :
    65537^len n≤2^(18*height n/10000000)*65536^(len n-gap n) := by
  have y := Nat.le_self_pow (by decide : 6≠0) (n+1)
  have c : 65537^len n≤2^((16*32768+1)*(len n/32768+1)) := by
    apply (Nat.pow_le_pow_right (by decide : 0<65537) (by omega : len n≤32768*(len n/32768+1))).trans
    rw [pow_mul 65537,pow_mul 2 (16*32768+1)];exact Nat.pow_le_pow_left weight _
  apply c.trans
  rw [show (65536:ℕ)=2^16 by decide,←pow_mul,←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by unfold len start gap height at *;omega)

def near (n : ℕ) (x y : ℕ) :=
  len n≤agree (fun i => run x i%2) y (len n)+gap n
theorem symm {n x y : ℕ} (h : near n x y) : near n y x := by
  unfold near agree at *
  simpa only [eq_comm] using h

theorem residue (f : ℕ → ℕ) (x d : ℕ) : agree f x d=agree f (x%2^d) d := by
  apply congrArg Finset.card
  apply filter_congr
  intro i I
  have e : i≤d := (mem_range.mp I).le
  have w := (DeepFork.shadow (x%2^d) (2^(d-i)*(x/2^d)) i).2
  rw [←mul_assoc,←pow_add,Nat.add_sub_of_le e,Nat.mod_add_div] at w
  have v : 2∣2^(d-i) := Nat.pow_dvd_pow 2 (show 1≤d-i by have := mem_range.mp I;omega)
  obtain ⟨k,h⟩ := v
  rw [w,h,mul_assoc 2,←mul_assoc,mul_comm _ 2,mul_assoc 2,Nat.add_mul_mod_self_left]

theorem few {n : ℕ} (a : 2^128≤n) (S : Finset ℕ) (x : ℕ)
    (h : ∀ y∈S,near n x y) (e : ∀ y∈S,∀ z∈S,run y (len n)=run z (len n)) :
    S.card≤2^(18*height n/10000000) := by
  let R := fun y => y%2^len n
  have inj : Set.InjOn R S := by
    intro y Y z Z t
    have l (v) : run v (len n)=run (R v) (len n)+3^odds (R v) (len n)*(v/2^len n) := by
      have q := (DeepFork.shadow (R v) (v/2^len n) (len n)).2
      unfold R at *
      rwa [Nat.mod_add_div] at q
    have q := e y Y z Z
    rw [l y,l z,t] at q
    have w := Nat.eq_of_mul_eq_mul_left (by positivity : 0<3^odds (R z) (len n)) (Nat.add_left_cancel q)
    have b := Nat.mod_add_div y (2^len n)
    unfold R at t
    rw [t,w,Nat.mod_add_div] at b;exact b.symm
  let f := fun i => run x i%2
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0<65536^(len n-gap n))
  apply le_trans _ (price a)
  apply le_trans _ (mass f (len n))
  rw [←card_image_of_injOn inj,←smul_eq_mul,←sum_const]
  apply le_trans (b:=∑ i∈S.image R,65536^agree f i (len n))
  · apply sum_le_sum
    intro i I
    obtain ⟨y,Y,rfl⟩ := mem_image.mp I
    apply Nat.pow_le_pow_right (by decide)
    unfold R
    rw [←residue]
    exact Nat.sub_le_iff_le_add.mpr (h y Y)
  exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr fun _ _ => mem_range.mpr
    (Nat.mod_lt _ (Nat.two_pow_pos _))) (fun _ _ _ => Nat.zero_le _)
#print axioms few
end GuardLinkSharpBall
