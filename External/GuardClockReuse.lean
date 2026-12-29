-- Lean 4.30.0-rc2. Source by source, every admissible endpoint scale is realised.
import GuardClockPortFloor
namespace GuardClockReuse
open GuardClockPortCost IslandPortTower IslandPortJoint IslandLadderLog IslandLadder
open IslandRestart IslandPortCharge CrossScale Clock24 OddCharge
noncomputable section

def Bin (n y : ℕ) := 2^n≤2*y ∧ y<2^(n+2)
def Fits (h n : ℕ) := Ready h ∧ 7*step h≤n ∧ n+step h≤h
def Edge (h n y z : ℕ) := ∃ x<2*2^h, src h x ∧
  Pair h (step h) (h-(n+step h)) ((h-n).sqrt^2) x y z

theorem position {x i h D n : ℕ} (w : First D x i) (a : D+n=h)
    (l : 2^h≤x) (u : x≤2^(h+1)) (v : i≤2^n) : Bin n (run x i) := by
  have b := (ordered x i).trans (Nat.mul_le_mul_right (run x i) (before w))
  have y : x≤2^D*(2*run x i) := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by decide : 0<3) (n:=odds x i))
    exact b.trans_eq (by ring)
  constructor
  · apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos D)
    rw [← pow_add,a];exact l.trans y
  have z := out w
  have c := Nat.mul_le_mul_right (2^D) v
  rw [mul_comm (2^n),← pow_add,a] at c
  apply Nat.lt_of_mul_lt_mul_left (a:=2^D)
  rw [← pow_add,← add_assoc,a,pow_add 2 h 2]
  rw [pow_succ] at u
  have := Nat.two_pow_pos h
  omega

theorem separate {m n y : ℕ} (a : Bin m y) (b : Bin n y) : n<m+3 := by
  by_contra! l
  have v := (Nat.pow_le_pow_right (by decide : 0<2) l).trans b.1
  rw [show m+3=m+2+1 by omega,pow_succ] at v
  have := a.2;omega

theorem location {h n y z : ℕ} (p : Fits h n) (e : Edge h n y z) :
    Bin n y ∧ Bin n z := by
  obtain ⟨x,u,g,⟨i,v,_,_,s,rfl⟩,⟨j,w,_,_,t,rfl⟩,_⟩ := e
  have l := g.1.1
  have b := p.2.2
  have a := p.2.1
  have c := p.1.2.trans (Nat.pow_le_pow_right (by decide : 0<2)
    (show step h≤n by omega))
  have q : h-(n+step h)+step h+n=h := by omega
  exact ⟨position s q (by omega) (by rw [pow_succ'];omega) (v.trans c),
    position t q (by omega) (by rw [pow_succ'];omega) (w.trans c)⟩

theorem universal {h x : ℕ} (l : x<2*2^h) (g : src h x) :
    ∀ n, Fits h n → ∃ y z, Edge h n y z ∧ Bin n y ∧ Bin n z ∧
      Pair h (step h) (h-(n+step h)) ((h-n).sqrt^2) x y z := by
  intro n p
  have b := p.2.2
  have a := p.2.1
  have t : 0<step h := Nat.mul_pos (by decide : 0<32768) (Nat.succ_pos _)
  obtain ⟨y,z,r⟩ := pair ((h-n).sqrt^2)
    (by omega : h-(n+step h)+8*step h≤h) t (x:=x)
    (fun v => g.2 (.inl v)) (fun v => g.2 (.inr v)) g.1.2
  have e : Edge h n y z := ⟨x,l,g,r⟩
  exact ⟨y,z,e,(location p e).1,(location p e).2,r⟩

theorem standard {h y z : ℕ} (p : Ready h) (e : RealEdge h y z) :
    Bin (7*step h) y ∧ Bin (7*step h) z := by
  have := p.1
  apply location (h:=h) ⟨p,le_rfl,by omega⟩
  unfold Edge
  rw [show 7*step h+step h=8*step h by omega,
      show h-7*step h=depth h+step h by unfold depth;omega]
  exact e

theorem octave {h j y z u v : ℕ} (p : Ready h) (q : Ready j)
    (a : RealEdge h y z) (b : RealEdge j u v)
    (r : y=u ∨ y=v ∨ z=u ∨ z=v) : h.log2=j.log2 := by
  obtain ⟨e,f⟩ := standard p a
  obtain ⟨g,i⟩ := standard q b
  have aux {x : ℕ} (s : Bin (7*step h) x) (t : Bin (7*step j) x) : h.log2=j.log2 := by
    have l := separate s t
    have n := separate t s
    unfold step at l n
    omega
  rcases r with rfl|rfl|rfl|rfl
  · exact aux e g
  · exact aux e i
  · exact aux f g
  exact aux f i
#print axioms universal
#print axioms octave
end
end GuardClockReuse
