import FloorVisits
namespace FloorRoot
open CrossScale Clock24 ChargeLanding OddCharge FoldShell WordCover WordClasses
open CentralSupport FloorBand FloorTernary FloorUnion GateTest
open Classical
def Hits (a y : Nat) := ∃ j, run y j=a
noncomputable def indicator (a y : Nat) := bit (Hits a y)

theorem double (root x : Nat) (p : root%2=1) : indicator root (2*x)=indicator root x := by
  have e : run (2*x) 1=x := by simp [run,T]
  have h : Hits root (2*x) ↔ Hits root x := by
    constructor
    · rintro ⟨j,a⟩
      cases j with
      | zero => rw [run] at a;omega
      | succ j => exact ⟨j,by rw [Nat.add_comm,shifted,e] at a;exact a⟩
    · rintro ⟨j,a⟩
      exact ⟨1+j,by rw [shifted,e,a]⟩
  simp only [indicator,bit,h]

section
variable (root : Nat) (odd : root%2=1)
include odd
theorem doubleInterval (a l : Nat) :
    sum (indicator root) a l ≤ sum (indicator root) (2*a) (2*l) := by
  induction l with
  | zero => simp [sum,bill]
  | succ l ih =>
    unfold sum at *
    rw [Nat.mul_succ,bill,bill,bill,← Nat.mul_add,double root _ odd]
    omega

omit odd in
theorem inside (a b c : Nat) (p : a≤b) (q : b≤c) :
    sum (indicator root) b (c-b) ≤ sum (indicator root) a (c-a) := by
  rw [show c-a=(b-a)+(c-b) by omega,join,show a+(b-a)=b by omega]
  exact Nat.le_add_left _ _

theorem shells (N m a : Nat) (h : N≤2^m*a) :
    sum (indicator root) a (N-a) ≤ m*sum (indicator root) N N := by
  induction m generalizing a with
  | zero => simp at h; simp [show N-a=0 by omega,sum,bill]
  | succ m ih =>
    rw [Nat.pow_succ,Nat.mul_assoc] at h
    have s := ih (2*a) h
    rw [Nat.succ_mul]
    by_cases p : N≤a
    · simp [show N-a=0 by omega,sum,bill]
    have d := doubleInterval root odd a (N-a)
    rw [show 2*(N-a)=2*N-2*a by omega] at d
    by_cases q : 2*a≤N
    · rw [show 2*N-2*a=(N-2*a)+N by omega,join,show 2*a+(N-2*a)=N by omega] at d
      omega
    · have r := inside root N (2*a) (2*N) (by omega) (by omega)
      rw [show 2*N-N=N by omega] at r
      omega

/-- Positive starts strictly below N. No contribution from zero. -/
noncomputable def prefixHits (N : Nat) := sum (indicator root) 1 (N-1)

theorem prefixShell (N m : Nat) (h : 0<N) :
    prefixHits root N ≤ (N-1)/2^m + m*sum (indicator root) N N := by
  let q := (N-1)/2^m
  have t : 0<2^m := Nat.pow_pos (by decide)
  have l : q≤N-1 := Nat.div_le_self _ _
  have e : N≤2^m*(1+q) := by
    have r := Nat.mod_lt (N-1) t
    have s := Nat.mod_add_div (N-1) (2^m)
    rw [Nat.mul_add,Nat.mul_one]
    unfold q
    omega
  have u (j : Nat) : sum (indicator root) 1 j ≤ j := by
    unfold sum
    induction j with
    | zero => exact Nat.le_refl _
    | succ j ih =>
      have r : indicator root (1+j) ≤ 1 := by unfold indicator bit;split <;> omega
      rw [bill];omega
  change sum (indicator root) 1 (N-1) ≤ q + _
  rw [show N-1=q+(N-(1+q)) by omega,join]
  exact Nat.add_le_add (u q) (shells root odd N m _ e)

theorem shellLower (N m c : Nat) (h : 0<N) (p : N≤c*prefixHits root N)
    (q : 2*c≤2^m) : N ≤ 2*c*m*sum (indicator root) N N := by
  have s := Nat.mul_le_mul_left c (prefixShell root odd N m h)
  rw [Nat.mul_add] at s
  have r := Nat.mul_le_mul_right ((N-1)/2^m) q
  have u := Nat.mod_add_div (N-1) (2^m)
  rw [Nat.mul_assoc] at r
  rw [Nat.mul_assoc (2*c),Nat.mul_assoc]
  omega


end

def Minimum (a : Nat) := 1<a ∧ a%3≠0 ∧ ¬Converges a ∧
    ∀ y, 0<y → y%3≠0 → ¬Converges y → a≤y

theorem minimum (h : ∃ x, 0<x ∧ ¬Converges x) :
    ∃ a, Minimum a ∧ a%4=3 ∧ (a%3=1 ∨ a%9=5) := by
  have ex : ∃ x, 0<x ∧ x%3≠0 ∧ ¬Converges x := by
    apply Classical.byContradiction
    intro e
    obtain ⟨x,p,g⟩ := h
    apply g
    apply (GateTest.equivalent.mp _ x p)
    intro B r u
    apply (GateTest.live_iff B).mpr
    have c : Converges (B+1) := Classical.byContradiction (fun f => e ⟨B+1,by omega,u,f⟩)
    obtain ⟨i,t⟩ := c
    exact ⟨i,by omega⟩
  obtain ⟨a,⟨p,u,f⟩,m⟩ := least (P:=fun x => 0<x ∧ x%3≠0 ∧ ¬Converges x) ex
  have g : 1<a := by
    apply Nat.lt_of_not_ge
    intro l
    exact f ⟨0,by rw [run];omega⟩
  have r : a%4=3 := by
    apply Classical.byContradiction
    intro e
    obtain ⟨i,b⟩ := GateTest.easy _ g e
    have t : ¬Converges (run a i) := by
      rintro ⟨j,k⟩
      exact f ⟨i+j,by rw [shifted,k]⟩
    have l := m _ ⟨GateTest.pos _ _ p,GateTest.unit _ _ u,t⟩
    omega
  refine ⟨a,⟨g,u,f,fun y b c t => m y ⟨b,c,t⟩⟩,r,?_⟩
  by_cases e : a%3=2 ∧ a%9≠5
  · let y := (2*a-1)/3
    have b : 0<y := by unfold y;omega
    have t : y%3≠0 := by unfold y;omega
    have q : T y=a := by unfold T y;split <;> omega
    have z : ¬Converges y := by
      rintro ⟨i,w⟩
      cases i with
      | zero => rw [run] at w;rw [w] at q;change 2=a at q;omega
      | succ i =>
        rw [Nat.add_comm,shifted] at w
        have c : run y 1=a := q
        exact f ⟨i,by rwa [c] at w⟩
    have l := m y ⟨b,t,z⟩
    unfold y at l;omega
  · omega

theorem outside {a y : Nat} (g : Minimum a) (r : Hits a y) (h : y%3≠0) :
    ¬Converges y ∧ ∀ j, a ≤ run y j := by
  obtain ⟨j,e⟩ := r
  have p : ¬Converges y := by
    intro f
    have z := (reach y j).mp f
    rw [e] at z
    exact g.2.2.1 z
  refine ⟨p,?_⟩
  intro i
  apply g.2.2.2 _ (GateTest.pos _ _ (by omega)) (GateTest.unit _ _ h)
  exact fun c => p ((reach y i).mpr c)

theorem unitAfter {y d : Nat} (h : 0<odds y d) : run y d%3≠0 := by
  induction d with
  | zero => simp [odds] at h
  | succ d ih =>
    rw [odds] at h
    by_cases e : 0<odds y d
    · have := ih e; rw [run];unfold T;split <;> omega
    · rw [run];unfold T;split <;> omega

theorem keyHit {a d y : Nat} (lo : 2^d≤y) (t : a<2^odds y d)
    (h : Hits a y) : Hits a (run y d) := by
  obtain ⟨i,e⟩ := h
  have v : d<i := by
    apply Nat.lt_of_not_ge
    intro b
    have := FloorVisits.early lo b
    omega
  exact ⟨i-d,by rw [← shifted,Nat.add_sub_of_le (by omega),e]⟩

#print axioms minimum
#print axioms outside

noncomputable def atRoot (a c d : Nat) (v : Key) :=
  if cost d v.2 ≤ 2*c*d ∧ Hits a v.1 then 1 else 0
theorem atBound (a c d : Nat) (v : Key) : atRoot a c d v ≤ 1 := by unfold atRoot; split <;> omega

theorem concentrate (a c d : Nat) (p : 0<d)
    (big : ∀ s, cost d s≤2*c*d → a<2^s)
    (h : 2^d≤c*sum (indicator a) (2^d) (2^d)) :
    2^d ≤ 2*c * count d (2^d) (atRoot a c d) := by
  have q (m : Nat) :
      2*c*d * sum (indicator a) (2^d) m ≤
      2*c*d * bill (fun i => atRoot a c d (key d (2^d+i))) m +
      bill (fun i => cost d (odds (2^d+i) d)) m := by
    unfold sum
    induction m with
    | zero => simp [bill]
    | succ m ih =>
      rw [bill,bill,bill,Nat.mul_add,Nat.mul_add]
      by_cases e : Hits a (2^d+m)
      · have g : indicator a (2^d+m)=1 := by simp [indicator,bit,e]
        rw [g]
        by_cases z : cost d (odds (2^d+m) d)≤2*c*d
        · have v := keyHit (y:=2^d+m) (Nat.le_add_right _ _) (big _ z) e
          have r : atRoot a c d (key d (2^d+m))=1 := by simp [atRoot,key,z,v]
          rw [r];omega
        · omega
      · have g : indicator a (2^d+m)=0 := by simp [indicator,bit,e]
        rw [g];omega
  have u := q (2^d)
  rw [variance,Nat.mul_comm (2*c) d,Nat.mul_assoc d,Nat.mul_assoc d (2*c)] at u
  have r := Nat.mul_le_mul_left d (Nat.mul_le_mul_left 2 h)
  rw [← Nat.mul_assoc 2 c,Nat.mul_left_comm d 2] at r
  apply Nat.le_of_mul_le_mul_left _ p
  unfold count
  omega

-- Specialization of the two error budgets from FloorTernary, with a single target.
noncomputable def single (a : Nat) (w : Nat → Nat → Nat) (c d J : Nat) (v : Key) :=
  if ∃ i<2^d, Fine w c d J (2^d+i) ∧ key d (2^d+i)=v then atRoot a c d v else 0

theorem retain (a : Nat) (w : Nat → Nat → Nat) (J c d : Nat) (p : 9*steps c ≤ d)
    (g : Flow w J) (low : 2*2^d ≤ 3^J) (high : 3^J ≤ 6*2^d)
    (big : ∀ s, cost d s≤2*c*d → a<2^s)
    (h : 2^d ≤ c * sum (indicator a) (2^d) (2^d)) :
    2^d ≤ 8*c * count d (2^d) (single a w c d J) := by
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
  have prv : count d (2^d) (atRoot a c d) ≤
      count d (2^d) (single a w c d J) + lost d (steps c) + sum F (2^d) (2^d) := by
    unfold count lost sum
    rw [← TripleAverage.add,← TripleAverage.add]
    apply HubVariance.mono
    intro i l
    by_cases z : Core (radius d (steps c)) (9*steps c) (2^d+i)
    · by_cases t : Hot w (48*c) J (2^d+i)
      · have b := atBound a c d (key d (2^d+i))
        have eq : F (2^d+i)=1 := by simp [F,bit,t]
        omega
      · rw [single,if_pos ⟨i,l,⟨z,t⟩,rfl⟩];omega
    · have b := atBound a c d (key d (2^d+i))
      simp only [bit,if_pos z];omega
  have pos : 0<d := by unfold steps at p;omega
  have r := concentrate a c d pos big h
  have t := rare c d p
  have u := Nat.mul_le_mul_left c prv
  simp only [Nat.mul_add,Nat.mul_assoc] at u q r t ⊢
  omega

theorem support (a : Nat) (w : Nat → Nat → Nat) (J c d : Nat) (p : 9*steps c ≤ d)
    (g : Flow w J) (low : 2*2^d ≤ 3^J) (high : 3^J ≤ 6*2^d)
    (big : ∀ s, cost d s≤2*c*d → a<2^s)
    (h : 2^d ≤ c * sum (indicator a) (2^d) (2^d)) :
    3^d ≤ (51*(8*c))^3 * CentralSupport.weight d (2^d) (single a w c d J) := by
  have b (v : Key) : single a w c d J v ≤ 1 := by
    unfold single
    split
    · exact atBound _ _ _ _
    · omega
  have u := uniform d (2^d) (51*(8*c)) _ b
  have r := Nat.mul_le_mul_left (51*3^d) (retain a w J c d p g low high big h)
  rw [← Nat.mul_assoc,Nat.mul_right_comm 51 (3^d) (8*c)] at r
  have t := Nat.le_of_mul_le_mul_right (Nat.le_trans r u)
    (Nat.pow_pos (by decide : 0<2))
  omega


#print axioms support
end FloorRoot
