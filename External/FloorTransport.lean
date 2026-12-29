import FloorTable
import BalanceLanding
import Q3ShellOdd

/-! Two odd steps from any prescribed high shell. Shortcut first hits
can land at an even multiple of the prescribed odd target. -/
namespace FloorTransport
open Finset FloorTable CrossScale Clock24 Q1Retention Q3ShellCount Competition.WordClock
variable {k h v y M D : ℕ}

theorem residue (u : ¬3∣M) : ∃ f : ℕ, 1≤f ∧ f≤12 ∧
    M%9=(2^f+3)%9 ∧ M%27≠(2^f+3)%27 := by
  have cert : ∀ r : Fin 27, ¬3∣r.val → ∃ f : Fin 13, 1≤f.val ∧
      r.val%9=(2^f.val+3)%9 ∧ r.val≠(2^f.val+3)%27 := by decide
  obtain ⟨f,l,a,b⟩ := cert ⟨M%27,Nat.mod_lt _ (by decide)⟩ (by dsimp; omega)
  have z := f.isLt
  change M%27%9=_ at a
  exact ⟨f.val,l,by omega,by omega,b⟩

theorem unitPower (u : ¬3∣y) (s : ℕ) : ¬3∣(2^s*y) := by
  intro e
  exact u ((Nat.Coprime.pow_right s (show Nat.Coprime 3 2 by decide)).dvd_of_dvd_mul_left e)

theorem scale (r : y ∈ shell k) (u : ¬3∣y) (a : k+13≤h) :
    ∃ s : ℕ, 13≤s ∧ s≤h+4 ∧ 9*2^h+8192 ≤ 2^s*y ∧ 2^s*y < 18*2^h := by
  obtain ⟨l,b⟩ := mem_Ico.mp r
  have p : 0 < y := (Nat.two_pow_pos _).trans_le l
  have w : ∃ s, 9*2^h ≤ 2^s*y := by
    refine ⟨h+4,?_⟩
    have t := Nat.le_mul_of_pos_right (2^(h+4)) p
    rw [pow_add] at *
    omega
  let s := Nat.find w
  have t : 9*2^h ≤ 2^s*y := Nat.find_spec w
  have j : 13≤s := by
    by_contra! e
    have z := Nat.mul_le_mul_right y (Nat.pow_le_pow_right (by decide : 0<2) e.le)
    have m := Nat.pow_le_pow_right (by decide : 0<2) a
    rw [pow_add] at m
    omega
  have c : s≤h+4 := by
    apply Nat.find_min'
    have f := Nat.le_mul_of_pos_right (2^(h+4)) p
    rw [pow_add] at *
    omega
  have d : 8192 ∣ 2^s*y := dvd_mul_of_dvd_left
    (pow_dvd_pow 2 j) _
  have g : 8192 ∣ 9*2^h := dvd_mul_of_dvd_right
    (pow_dvd_pow 2 (show 13≤h by omega)) _
  have v := unitPower u s
  have e := Nat.find_min w (show s-1 < s by omega)
  refine ⟨s,j,c,?_⟩
  rw [show s=s-1+1 by omega,pow_succ',mul_assoc] at t v d ⊢
  omega

theorem two (r : y ∈ shell k) (u : ¬3∣y) (a : k+13≤h) :
    ∃ b z e f : ℕ, b ∈ box h ∧ b%2=1 ∧ ¬3∣b ∧ 2^k ≤ z ∧ z%2=1 ∧
      0<e ∧ 0<f ∧ f+e≤h+4 ∧ 2^f*z=3*b+1 ∧ 2^e*y=3*z+1 := by
  obtain ⟨s,l,t,m,n⟩ := scale r u a
  obtain ⟨f,p,q,g,w⟩ := residue (unitPower u s)
  let e := s-f
  have ep : 0<e := by unfold e;omega
  let L := 2^e*y
  have v : 2^s*y = 2^f*L := by
    unfold L
    rw [←mul_assoc,←pow_add,show f+e=s by unfold e;omega]
  have d : 2^f*L ≡ 2^f*1 [MOD 3] := by
    rw [v] at g
    unfold Nat.ModEq
    rw [mul_one];omega
  have c : L ≡ 1 [MOD 3] := Nat.ModEq.cancel_left_of_coprime
    (Nat.Coprime.pow_right f (show Nat.Coprime 3 2 by decide)) d
  unfold Nat.ModEq at c
  let z := (L-1)/3
  have eq : L=3*z+1 := by unfold z;omega
  have i : z%2=1 := by
    have t : 2 ∣ L := dvd_mul_of_dvd_left (dvd_pow_self 2 ep.ne') y
    omega
  have lo : 2^k ≤ z := by
    have t := Nat.mul_le_mul_right L (Nat.pow_le_pow_right (by decide : 0<2) q)
    have b := Nat.pow_le_pow_right (by decide : 0<2) a
    rw [pow_add] at b
    rw [v] at m
    omega
  have j : 2^s*y=3*(2^f*z)+2^f := by rw [v,eq];ring
  let b := (2^f*z-1)/3
  have d : 2 ∣ 2^f*z := dvd_mul_of_dvd_left (dvd_pow_self 2 ((show 0<f from p).ne')) z
  have z₁ : 2^f*z=3*b+1 := by unfold b;omega
  have v₁ := Nat.pow_le_pow_right (by decide : 0<2) q
  refine ⟨b,z,e,f,mem_Ico.mpr ?_,by omega,by omega,lo,i,ep,p,by unfold e;omega,z₁,eq⟩
  rw [pow_succ]
  clear * - j z₁ v₁ m n
  have := Nat.two_pow_pos f
  omega

theorem carry (r : y ∈ shell k) (u : ¬3∣y) (a : k+13≤h) :
    ∃ b ∈ box h, b%2=1 ∧ ¬3∣b ∧ 2^k ≤ S b ∧ S (S b) = oddPart y ∧
      ∃ j ≤ h+4, run b j=y ∧ ∀ i < j, 2^k ≤ run b i := by
  obtain ⟨b,z,e,f,m,o,d,l,g,p,q,t,v,w⟩ := two r u a
  have c : Path b [f] z := .cons o q v (.nil _)
  have s : Path b [f,e] y := .cons o q v (.cons g p w (.nil _))
  obtain ⟨x,i,_⟩ := pathClock c
  obtain ⟨x',i',_⟩ := pathClock s
  have g₁ := Q3ShellOdd.project b [f].sum
  have g₂ := Q3ShellOdd.project b [f,e].sum
  rw [x,i,od _ o,od _ g] at g₁
  rw [x',i',od _ o] at g₂
  change z = S b at g₁
  change oddPart y = S (S b) at g₂
  simp only [List.sum_cons,List.sum_nil,add_zero] at x x'
  refine ⟨b,m,o,d,by rwa [←g₁],g₂.symm,f+e,t,x',?_⟩
  intro j hj
  have L : 2^k ≤ b := (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show k≤h by omega)).trans (mem_Ico.mp m).1
  by_cases h₀ : j < f
  · exact BalanceLanding.block o v L (by omega) h₀
  have b₀ := Nat.mul_le_mul_left 2 (mem_Ico.mp r).1
  rw [←pow_succ'] at b₀
  have j₀ : 2^k ≤ 2*y := (Nat.pow_le_pow_right (by decide : 0<2)
    (show k≤k-1+1 by omega)).trans b₀
  rw [show j=f+(j-f) by omega,shifted,x]
  exact BalanceLanding.block g w l j₀ (by omega)

theorem points (r : y ∈ shell k) (u : ¬3∣y) (a : k+13≤h) (p : unproved D y) :
    y ∈ FloorTable.points h k D := by
  obtain ⟨b,m,_,_,_,_,j,t,x,w⟩ := carry r u a
  apply mem_biUnion.mpr
  refine ⟨b,m,mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_range.mpr (by omega),
    fun i hi => w i (mem_range.mp hi),by rwa [x],by rwa [x]⟩,x⟩⟩

theorem normalize (p : v < 2^k) (o : v%2=1) (u : ¬3∣v) :
    ∃ y ∈ shell k, ¬3∣y ∧ oddPart y = v := by
  have t : v ≠ 0 := by omega
  have l := (Nat.log2_lt t).mpr p
  let d := k-1-v.log2
  have e : d + v.log2 = k-1 := by unfold d;omega
  have c : d + (v.log2+1) = k := by omega
  refine ⟨2^d*v,mem_Ico.mpr ⟨?_,?_⟩,unitPower u d,?_⟩
  · rw [←e,pow_add]
    exact Nat.mul_le_mul_left _ (Nat.log2_self_le t)
  · rw [←c,pow_add]
    exact Nat.mul_lt_mul_of_pos_left Nat.lt_log2_self (Nat.two_pow_pos d)
  · clear * - d o
    induction d with
    | zero => simpa using od v o
    | succ d ih => rw [pow_succ',mul_assoc,ev,ih]

theorem lift (p : v < 2^k) (o : v%2=1) (u : ¬3∣v) (a : k+13≤h) :
    ∃ b ∈ box h, b%2=1 ∧ ¬3∣b ∧ 2^k ≤ S b ∧ S (S b) = v ∧
      ∃ j ≤ h+4, run b j ∈ shell k ∧ oddPart (run b j) = v ∧ ∀ i < j, 2^k ≤ run b i := by
  obtain ⟨y,r,w,c⟩ := normalize p o u
  obtain ⟨b,m,g,q,l,d,j,t,x,f⟩ := carry r w a
  exact ⟨b,m,g,q,l,d.trans c,j,t,by rwa [x],by rwa [x],f⟩

theorem project (p : v < 2^k) (o : v%2=1) (u : ¬3∣v) (a : k+13≤h)
    (m : unproved D v) : v ∈ (FloorTable.points h k D).image oddPart := by
  obtain ⟨y,r,w,c⟩ := normalize p o u
  refine mem_image.mpr ⟨y,points r w a ?_,c⟩
  rw [unproved,decide_eq_true_eq] at m ⊢
  intro b
  obtain ⟨i,hi,e⟩ := mem_image.mp b
  obtain ⟨j,z,f⟩ := Q3ShellOdd.strip y ((Nat.two_pow_pos _).trans_le (mem_Ico.mp r).1)
  rw [c] at f
  by_cases l : j ≤ i
  · have := mem_range.mp hi
    exact m (mem_image.mpr ⟨i-j,mem_range.mpr (by omega),
      by rw [←f,←shifted,Nat.add_sub_of_le l,e]⟩)
  have g := Q3ShellOdd.project y i
  rw [e,od 1 (by decide),c] at g
  have a₁ := ChargeLanding.splitOdds y i (j-i)
  rw [Nat.add_sub_of_le (by omega : i ≤ j),z] at a₁
  rw [show odds y i=0 by omega] at g
  exact m (mem_image.mpr ⟨0,mem_range.mpr (by omega),g.symm⟩)

#print axioms residue
#print axioms two
#print axioms carry
#print axioms points
#print axioms lift
#print axioms project

theorem cardinal (a : k+13≤h) (D : ℕ) :
    ((range (2^k)).filter fun v => v%2=1 ∧ ¬3∣v ∧ unproved D v).card ≤
      (FloorTable.points h k D).card := by
  apply le_trans _ (card_image_le (s:=FloorTable.points h k D) (f:=oddPart))
  apply card_le_card
  intro v hv
  obtain ⟨l,o,u,p⟩ := mem_filter.mp hv
  exact project (mem_range.mp l) o u a p

#print axioms cardinal
end FloorTransport
