import FloorBand
namespace FloorTernary
open CrossScale Clock24 OddCharge FoldShell WordCover WordClasses CentralSupport
open Classical

def Flow (w : Nat → Nat → Nat) (J : Nat) :=
  0<w 0 0 ∧ ∀ j<J, ∀ r<3^j,
    w j r=w (j+1) r+w (j+1) (r+3^j)+w (j+1) (r+3^j+3^j)

def Hot (w : Nat → Nat → Nat) (K j x : Nat) :=
  ∃ i≤j, K*w 0 0 < 3^i * w i (x%3^i)

noncomputable def paid (w : Nat → Nat → Nat) (K j x : Nat) :=
  if Hot w K j x then 3^j*w j x else 0

theorem column (w : Nat → Nat → Nat) (K J j x v : Nat) (_t : j<J)
    (_h : x<3^j) (e : v%3^j=x) (a : v<3^(j+1)) :
    (K*w 0 0)*bit (Hot w K (j+1) v) + (if Hot w K j x then 3^(j+1)*w (j+1) v else 0)
    ≤ (K*w 0 0)*bit (Hot w K j x) + paid w K (j+1) v := by
  have m (i : Nat) (l : i≤j) : v%3^i=x%3^i := by
    rw [← e,Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 3 l)]
  by_cases p : Hot w K j x
  · have q : Hot w K (j+1) v := by
      obtain ⟨i,l,r⟩ := p
      exact ⟨i,by omega,by rwa [m i l]⟩
    simp [paid,bit,p,q]
  · by_cases q : Hot w K (j+1) v
    · simp only [paid,bit,if_pos q,if_neg p,Nat.mul_one,Nat.add_zero,Nat.mul_zero,Nat.zero_add]
      obtain ⟨i,l,r⟩ := q
      by_cases g : i≤j
      · exact False.elim (p ⟨i,g,by rwa [← m i g]⟩)
      · rw [show i=j+1 by omega,Nat.mod_eq_of_lt a] at r
        exact Nat.le_of_lt r
    · simp [paid,bit,p,q]

theorem split3 (f : Nat → Nat) (j : Nat) :
    bill f (3^(j+1)) =
    bill (fun x => f x+f (x+3^j)+f (x+3^j+3^j)) (3^j) := by
  have u := FoldShell.join f 0 (3^j) (3^j)
  have v := FoldShell.join f 0 (3^j+3^j) (3^j)
  unfold sum at u v
  simp only [Nat.zero_add] at u v
  rw [Nat.pow_succ,show 3^j*3=3^j+3^j+3^j by omega,v,u,TripleAverage.add,TripleAverage.add]
  simp only [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]

theorem weak (w : Nat → Nat → Nat) (J K : Nat) (g : Flow w J) (k : 0<K) :
    K * bill (fun i => bit (Hot w K J i)) (3^J) ≤ 3^J := by
  let X := K*w 0 0
  let f := fun j i => X*bit (Hot w K j i)
  have aux (j : Nat) (l : j≤J) :
      bill (f j) (3^j) ≤ bill (paid w K j) (3^j) := by
    induction j with
    | zero =>
      have u : ¬ Hot w K 0 0 := by
        rintro ⟨i,t,p⟩
        have b := Nat.mul_le_mul_right (w 0 0) k
        rw [show i=0 by omega] at p
        simp at p
        change 1*w 0 0≤_ at b
        rw [Nat.one_mul] at b
        omega
      simp [bill,f,bit,u]
    | succ j ih =>
      have a := Nat.mul_le_mul_left 3 (ih (by omega))
      rw [← TripleAverage.scale,← TripleAverage.scale] at a
      rw [split3,split3 (paid w K (j+1))]
      apply Nat.le_of_add_le_add_right (b:=bill (fun x => 3 * paid w K j x) (3^j))
      apply Nat.le_trans _ (Nat.add_le_add_left a _)
      rw [← TripleAverage.add,← TripleAverage.add]
      apply HubVariance.mono
      intro x t
      have p := column w K J j x x l t (Nat.mod_eq_of_lt t) (by rw [Nat.pow_succ];omega)
      have q := column w K J j x (x+3^j) l t (by rw [Nat.add_mod_right,Nat.mod_eq_of_lt t]) (by rw [Nat.pow_succ];omega)
      have r := column w K J j x (x+3^j+3^j) l t (by rw [Nat.add_mod_right,Nat.add_mod_right,Nat.mod_eq_of_lt t]) (by rw [Nat.pow_succ];omega)
      unfold f X
      by_cases e : Hot w K j x
      · rw [paid,if_pos e,g.2 j l x t,← Nat.mul_assoc 3 (3^j),Nat.mul_add,Nat.mul_add]
        simp only [if_pos e,Nat.pow_succ,Nat.mul_comm (3^j) 3] at p q r
        omega
      · simp only [if_neg e] at p q r
        rw [paid,if_neg e];omega
  have h (j : Nat) (l : j≤J) : bill (w j) (3^j) = w 0 0 := by
    induction j with
    | zero => simp [bill]
    | succ j ih =>
      rw [split3,← ih (by omega)]
      exact Competition.sumEq (fun x t => (g.2 j l x t).symm)
  have z : bill (paid w K J) (3^J) ≤ 3^J*w 0 0 := by
    conv => rhs; rw [← h J (Nat.le_refl _),← TripleAverage.scale]
    apply HubVariance.mono
    intro i _
    unfold paid
    split <;> omega
  have b := Nat.le_trans (aux J (Nat.le_refl _)) z
  unfold f X at b
  rw [TripleAverage.scale,Nat.mul_right_comm] at b
  exact Nat.le_of_mul_le_mul_right b g.1

open FloorBand FloorUnion
def Fine (w : Nat → Nat → Nat) (c d J x : Nat) :=
  Core (radius d (steps c)) (9*steps c) x ∧ ¬ Hot w (48*c) J x
noncomputable def selected (w : Nat → Nat → Nat) (c d J : Nat) (v : Key) :=
  if ∃ i<2^d, Fine w c d J (2^d+i) ∧ key d (2^d+i)=v then center c d v else 0

theorem retain (w : Nat → Nat → Nat) (J c d : Nat) (p : 9*steps c ≤ d)
    (g : Flow w J) (low : 2*2^d ≤ 3^J) (high : 3^J ≤ 6*2^d)
    (h : 2^d ≤ c * sum live (2^d) (2^d)) :
    2^d ≤ 8*c * count d (2^d) (selected w c d J) := by
  let F := fun x => bit (Hot w (48*c) J x)
  have cp : 0<c := by
    have := Nat.pow_pos (by decide : 0<2) (n:=d)
    by_cases e : c=0
    · rw [e,Nat.zero_mul] at h;omega
    · omega
  have q : 8*c * sum F (2^d) (2^d) ≤ 2^d := by
    have u := weak w J (48*c) g (by omega)
    change 48*c*bill F (3^J) ≤ _ at u
    have l : sum F (2^d) (2^d) ≤ bill F (3^J) := by
      have z := FoldShell.join F 0 (2^d+2^d) (3^J-(2^d+2^d))
      rw [Nat.add_sub_of_le (by omega),FoldShell.join F 0 (2^d),Nat.zero_add] at z
      have a : sum F 0 (3^J)=bill F (3^J) := by simp [sum]
      omega
    have v := Nat.mul_le_mul_left (48*c) l
    simp only [Nat.mul_assoc] at u v ⊢
    omega
  have a : count d (2^d) (center c d) ≤
      count d (2^d) (selected w c d J) + lost d (steps c) + sum F (2^d) (2^d) := by
    unfold count lost sum
    rw [← TripleAverage.add,← TripleAverage.add]
    apply HubVariance.mono
    intro i l
    by_cases z : Core (radius d (steps c)) (9*steps c) (2^d+i)
    · by_cases t : Hot w (48*c) J (2^d+i)
      · have b := centerBound c d (key d (2^d+i))
        have eq : F (2^d+i)=1 := by simp [F,bit,t]
        omega
      · rw [selected,if_pos ⟨i,l,⟨z,t⟩,rfl⟩];omega
    · have b := centerBound c d (key d (2^d+i))
      simp only [bit,if_pos z];omega
  have pos : 0<d := by unfold steps at p;omega
  have r := concentration c d _ pos h
  have t := rare c d p
  have u := Nat.mul_le_mul_left c a
  simp only [Nat.mul_add,Nat.mul_assoc] at u q r t ⊢
  omega

theorem support (w : Nat → Nat → Nat) (J c d : Nat) (p : 9*steps c ≤ d)
    (g : Flow w J) (low : 2*2^d ≤ 3^J) (high : 3^J ≤ 6*2^d)
    (h : 2^d ≤ c * sum live (2^d) (2^d)) :
    3^d ≤ (51*(8*c))^3 * CentralSupport.weight d (2^d) (selected w c d J) := by
  have b (v : Key) : selected w c d J v ≤ 1 := by
    unfold selected
    split
    · exact centerBound _ _ _
    · omega
  have u := uniform d (2^d) (51*(8*c)) _ b
  have r := Nat.mul_le_mul_left (51*3^d) (retain w J c d p g low high h)
  rw [← Nat.mul_assoc,Nat.mul_right_comm 51 (3^d) (8*c)] at r
  have t := Nat.le_of_mul_le_mul_right (Nat.le_trans r u)
    (Nat.pow_pos (by decide : 0<2))
  omega

#print axioms weak
#print axioms retain
#print axioms support
end FloorTernary

namespace FloorTernary
open FloorBand FloorUnion CrossScale Clock24 OddCharge FoldShell WordCover WordClasses CentralSupport HeightGain
open Classical

def check (w : Nat → Nat → Nat) (c d J M : Nat) (v : Key) :=
  cost d v.2 ≤ 2*c*d ∧ ∃ i<2^d, Test (radius d (steps c)) (9*steps c) M (2^d+i) ∧
    ¬Hot w (48*c) J (2^d+i) ∧ key d (2^d+i)=v

noncomputable def screen (w : Nat → Nat → Nat) (c d J M H : Nat) :=
  CentralSupport.weight d (2^d) (fun v => if check w c d J M v then miss H v.1 else 0)

theorem screenBound (w : Nat → Nat → Nat) (c d J M H : Nat) :
    CentralSupport.weight d (2^d) (selected w c d J) ≤ screen w c d J M H := by
  unfold screen CentralSupport.weight
  generalize keys d (2^d) (2^d) = l
  induction l with
  | nil => exact Nat.le_refl _
  | cons v l ih =>
    rw [total,total]
    apply Nat.add_le_add _ ih
    apply Nat.mul_le_mul_right
    unfold selected center
    split
    · rename_i a
      obtain ⟨i,b,⟨q,t⟩,e⟩ := a
      split
      · rename_i h
        have s : check w c d J M v :=
          ⟨h,i,b,⟨fun y g j _ r => q.1 ⟨y,g,j,r⟩,q.2⟩,t,e⟩
        simpa only [if_pos s] using (show live v.1 ≤ (fun k => if check w c d J M k then miss H k.1 else 0) v from by
          simp only [if_pos s];exact FoldShell.dom _ _)
      · exact Nat.zero_le _
    · exact Nat.zero_le _

theorem emptyScreen (g : ∀ x, 0<x → GateTest.Converges x)
    (w : Nat → Nat → Nat) (c d J M : Nat) : ∃ H, screen w c d J M H=0 := by
  have upper (x t : Nat) : ∃ H, ∀ i≤t, run x i≤H := by
    induction t with
    | zero => exact ⟨x,fun i p => by rw [show i=0 by omega,run];omega⟩
    | succ t ih =>
      obtain ⟨H,p⟩ := ih
      refine ⟨H+run x (t+1),?_⟩
      intro i l
      by_cases u : i≤t
      · exact Nat.le_trans (p i u) (Nat.le_add_right _ _)
      · rw [show i=t+1 by omega];omega
  have aux (l : List Key) : ∃ H, ∀ h≥H,
      total l (fun v => (if check w c d J M v then miss h v.1 else 0)*3^(d-v.2))=0 := by
    induction l with
    | nil => exact ⟨0,fun _ _ => rfl⟩
    | cons v l ih =>
      obtain ⟨H,p⟩ := ih
      by_cases a : check w c d J M v
      · have pos : 0<v.1 := by
          obtain ⟨_,i,_,_,_,e⟩ := a
          rw [← e]
          exact GateTest.pos _ _ (Nat.lt_of_lt_of_le (Nat.pow_pos (by decide : 0<2)) (Nat.le_add_right _ _))
        obtain ⟨j,e⟩ := g _ pos
        obtain ⟨B,u⟩ := upper v.1 j
        refine ⟨H+B,?_⟩
        intro h r
        have s : Safe h v.1 := ⟨j,e,fun i l => Nat.le_trans (u i l) (by omega)⟩
        rw [total,p h (by omega)]
        simp [a,miss,s]
      · exact ⟨H,fun h l => by rw [total,p h l];simp [a]⟩
  obtain ⟨H,p⟩ := aux (keys d (2^d) (2^d))
  exact ⟨H,p H (Nat.le_refl _)⟩

#print axioms screenBound
#print axioms emptyScreen
end FloorTernary
