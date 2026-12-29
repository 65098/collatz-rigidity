-- Lean 4.30.0-rc2. For nonvanishing split mass in a sqrt-width band, a bounded digit return is necessary.
import StripBillRange
namespace StripBillBlock
open StripBillRange GuardSourceTower GuardBloomCost InverseExit Classical Clock24 CrossScale
noncomputable section

def alone (S : ℕ → Finset ℕ) (d i : ℕ) := (S i).filter fun y =>
  ∀ j< i, i≤j+d → y%2^(j+1)∉S j

theorem width {S : ℕ → Finset ℕ} {u M : ℕ} (a : ∀ i, ∀ _x∈S i, u≤ i ∧ i<u+M)
    (d i y : ℕ) : (visits (alone S d) i y).card ≤ M/(d+1)+1 := by
  let V := visits (alone S d) i y
  have loc {j : ℕ} (z : j∈V) : u≤j ∧ j<u+M :=
    a _ _ (Finset.mem_filter.mp (Finset.mem_filter.mp z).2).1
  have space {j k : ℕ} (b : j∈V) (c : k∈V) (l : j<k) : j+d<k := by
    by_contra! g
    have e := (Finset.mem_filter.mp (Finset.mem_filter.mp c).2).2 j l g
    rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega : j+1≤k+1))] at e
    exact e (Finset.mem_filter.mp (Finset.mem_filter.mp b).2).1
  rw [← Finset.card_range (M/(d+1)+1)]
  apply Finset.card_le_card_of_injOn (fun j => (j-u)/(d+1))
  · intro j z
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
      (show j-u≤M by have := loc z;omega)))
  intro j b k c e
  have r {j k : ℕ} (t : j∈V) (v : k∈V) (l : j<k) : (j-u)/(d+1)<(k-u)/(d+1) := by
    have f : j-u+(d+1)≤k-u := by have := space t v l;have := loc t;omega
    have z := Nat.div_le_div_right (c:=d+1) f
    rw [Nat.add_div_right _ (Nat.succ_pos _)] at z
    exact z
  rcases lt_trichotomy j k with l|l|l
  · exact False.elim ((r b c l).ne e)
  · exact l
  exact False.elim ((r c b l).ne e.symm)

theorem bound : ∃ C : ℝ, 0≤C ∧ ∀ {S : ℕ → Finset ℕ} {r H u M : ℕ}, inside S r H →
    (∀ i, ∀ _x∈S i, u≤ i ∧ i<u+M) → 1≤H → ∀ d N, H^2≤N →
      H*weight (alone S d) N ≤ C*(((M/(d+1):ℕ):ℝ)+2) := by
  obtain ⟨C,l,v⟩ := StripBillRange.first
  refine ⟨C,l,?_⟩
  intro S r H u M p a t d N n
  have g : inside (alone S d) r H :=
    ⟨fun i => (Finset.filter_subset _ _).trans (p.1 i),fun i x b => p.2 i x (Finset.mem_filter.mp b).1⟩
  have e : low (alone S d) (M/(d+1)+1) = alone S d := by
    funext i
    exact Finset.filter_true_of_mem fun y _ => width a d i y
  have h := v g t (M/(d+1)+1) N n
  rw [e,Nat.cast_add,Nat.cast_one] at h
  linarith only [h]

theorem pair {S : ℕ → Finset ℕ} {L A K r d i y : ℕ} (l : L<2^r)
    (f : Fits S) (p : ∀ j, ∀ z∈S j, r≤j ∧ 2^j≤z ∧ ∃ a, Bill L A K z a)
    (u : y∈S i) (v : y∉alone S d i) :
    ∃ j< i, i≤j+d ∧ ∃ x∈S j, ∃ t<2^d, 0<t ∧ y=x+2^(j+1)*t ∧
      ∃ a b, Bill L A (K-odds x (j-r)) (run x (j-r)) a ∧
        Bill L A (K-odds x (j-r)) (run x (j-r)+3^odds x (j-r)*(2^(r+1)*t)) b := by
  have z : ¬(∀ j< i, i≤j+d → y%2^(j+1)∉S j) := fun e => v (Finset.mem_filter.mpr ⟨u,e⟩)
  push Not at z
  obtain ⟨j,b,c,g⟩ := z
  let x := y%2^(j+1)
  let t := y/2^(j+1)
  have e : y=x+2^(j+1)*t := (Nat.mod_add_div _ _).symm
  obtain ⟨w,k,a,m⟩ := p j x g
  obtain ⟨_,q,B,n⟩ := p i y u
  have h : 2^(j-r)*L<x := by
    apply lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left l (Nat.two_pow_pos (j-r)))
    rw [← pow_add,Nat.sub_add_cancel w];exact k
  have o : t<2^d := by
    apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
    rw [← pow_add]
    exact (Finset.mem_range.mp (f i u)).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have s : 0<t := (Nat.div_pos ((Nat.pow_le_pow_right (by decide : 0<2) b).trans q)
    (Nat.two_pow_pos _))
  refine ⟨j,b,c,x,g,t,o,s,e,a,B,((InversePrefix.cut h).mp m).2,?_⟩
  have J : 2^(j-r)*L<y := h.trans_le (by omega)
  have E : y=x+2^(j-r)*(2^(r+1)*t) := by
    rw [← mul_assoc,← pow_add,show j-r+(r+1)=j+1 by omega];exact e
  have D := ((InversePrefix.cut J).mp n).2
  have P := DeepFork.shadow x (2^(r+1)*t) (j-r)
  rw [E,P.1,P.2] at D
  exact D

#print axioms bound
#print axioms pair
end
end StripBillBlock
