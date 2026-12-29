import DeepTriple
namespace WordTriples
open CrossScale Clock24 LandingLift LandingMargins TripleAverage OddCharge

def source (c t x : Nat) := c+2^t*x
def offset (c t : Nat) := run c t+3^(odds c t)

theorem size (c t : Nat) (h : c<2^t) : run c t < 2*3^(odds c t) := by
  have e : ∀ j : Nat, top c j ≤ 3^(odds c j)*(c+2^j-1) := by
    intro j
    induction j with
    | zero => simp [top,odds,run]
    | succ j ih =>
      have a := Nat.pow_pos (n:=j) (by decide : 0<2)
      have g : c+2^(j+1)-1=c+2^j-1+2^j := by rw [Nat.pow_succ];omega
      rw [g,odds,Nat.pow_add]
      rcases update c j with p|p
      · rw [p.1,p.2.1,Nat.pow_zero,Nat.mul_one,Nat.mul_add];omega
      · rw [p.1,p.2.1,Nat.pow_one,Nat.mul_comm _ 3,Nat.mul_add, Nat.mul_assoc 3]
        have b := Nat.mul_le_mul_right (2^j) (show 1≤3*3^(odds c j) from Nat.mul_pos
          (by decide) (Nat.pow_pos (by decide)))
        rw [Nat.one_mul] at b
        omega
  have w := Nat.lt_of_le_of_lt (e t) (Nat.mul_lt_mul_of_pos_left
    (show c+2^t-1<2^t*2 by omega) (Nat.pow_pos (by decide)))
  unfold top at w
  rw [show 3^odds c t*(2^t*2)=2^t*(2*3^odds c t) by ac_rfl] at w
  exact Nat.lt_of_mul_lt_mul_left w

theorem fixedWord (c t x : Nat) : ∀ j≤t, odds (source c t x) j=odds c j ∧
    run (source c t x) j=run c j+3^odds c j*(2^(t-j)*x) := by
  intro j h
  unfold source
  rw [show 2^t=2^j*2^(t-j) by rw [← Nat.pow_add,Nat.add_sub_of_le h],Nat.mul_assoc]
  exact DeepFork.shadow _ _ _

theorem prepend (c t x b : Nat) (p : 8<x)
    (h : Hits 8 (run c t+3^odds c t*x) b) : Hits 8 (source c t x) b := by
  obtain ⟨i,e,u,g⟩ := h
  have q := (DeepFork.shadow c x t).2
  refine ⟨t+i,?_,u,?_⟩
  · unfold source;rw [shifted,q,e]
  intro j hj
  by_cases a : j<t
  · rw [(fixedWord _ _ _ j (by omega)).2]
    have m := Nat.mul_le_mul_right x (show 1≤3^odds c j * 2^(t-j) from
      Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))
    rw [Nat.one_mul,Nat.mul_assoc] at m
    omega
  unfold source
  rw [show j=t+(j-t) by omega,shifted,q]
  exact g _ (by omega)

theorem uniform (s b P Q K : Nat) (pb : 0<b)
    (x : Margin 5 P) (y : Margin 7 Q) (z : Margin 8 K) :
    ∃ J, ∀ m≥J, ∀ c t, c<2^t → odds c t=s →
      let n := b*m
      ∃ q<m, ∃ d<n, n ≤ (P*Q*K)*score
        (FA (3^s*48) (offset c t) n)
        (FB (3^s*48) (offset c t) n b m)
        (FC (3^s*12) (offset c t) n) n q d := by
  have fin (B : Nat) : ∃ J, ∀ m≥J, ∀ F<B, let n := b*m
      ∃ q<m, ∃ d<n, n ≤ (P*Q*K)*score
        (FA (3^s*48) F n) (FB (3^s*48) F n b m) (FC (3^s*12) F n) n q d := by
    induction B with
    | zero => exact ⟨0,by intro m h F hf;omega⟩
    | succ B ih =>
      obtain ⟨j,a⟩ := ih
      obtain ⟨k,g⟩ := generic (3^s*48) (3^s*12) B
        (Nat.mul_pos (Nat.pow_pos (by decide)) (by decide))
        (Nat.mul_pos (Nat.pow_pos (by decide)) (by decide)) P Q K 1 b (by decide) pb x y z
      refine ⟨j+k,?_⟩
      intro m hm F hf
      by_cases e : F=B
      · subst F
        simpa only [Nat.one_mul] using g m (by omega)
      exact a m (by omega) F (by omega)
  obtain ⟨j,h⟩ := fin (3*3^s)
  refine ⟨j,?_⟩
  intro m hm c t p g
  apply h m hm
  have f := size c t p
  unfold offset
  rw [g] at f ⊢
  omega
#print axioms uniform

noncomputable def success (s b m c t a q d : Nat) :=
  FA (3^s*48) (offset c t) (b*m) a *
   (FB (3^s*48) (offset c t) (b*m) b m a q * FC (3^s*12) (offset c t) (b*m) a d)

theorem paid (s b m c t a q d : Nat) (hc : odds c t=s) (ha : a<b*m) :
    let n := b*m
    let u := source c t (X n a)
    let v := source c t (Y n a b (3*m+q))
    let w := source c t (W n a d)
    success s b m c t a q d ≤ 1 ∧
    (success s b m c t a q d=1 →
      Hits 8 u 5 ∧ Hits 8 v 7 ∧ Hits 8 w 8 ∧
      v=u+2^t*step n b (3*m+q) ∧
      SiblingHub.S w = u+(3*c+1+2^t*(far n d-1))) := by
  subst s
  let n := b*m
  let F := offset c t
  let L := 3^odds c t
  have h1 := flagSpec 5 (L*48*(24*n+a)+F)
  have h2 := flagSpec 7 (L*48*(24*n+a+b*(3*m+q))+F)
  have h3 := flagSpec 8 (L*12*(120*n+a+d)+F)
  refine ⟨Nat.mul_le_mul h1.1 (Nat.mul_le_mul h2.1 h3.1),?_⟩
  intro e
  change flag 5 (L*48*(24*n+a)+F) * (flag 7 (L*48*(24*n+a+b*(3*m+q))+F) *
    flag 8 (L*12*(120*n+a+d)+F))=1 at e
  have left (x y : Nat) (p : x*y=1) : x=1 := Nat.eq_one_of_dvd_one ⟨y,p.symm⟩
  have right (x y : Nat) (p : x*y=1) : y=1 := left y x (by rw [Nat.mul_comm];exact p)
  have g := right _ _ e
  have i := h1.2.mp (left _ _ e)
  have j := h2.2.mp (left _ _ g)
  have k := h3.2.mp (right _ _ g)
  have eq (D y : Nat) : run c t+3^odds c t*(D*y+1)=L*D*y+F := by
    unfold L F offset
    rw [Nat.mul_add,Nat.mul_one,← Nat.mul_assoc];omega
  change a<n at ha
  refine ⟨prepend _ _ _ _ ?_ ?_,prepend _ _ _ _ ?_ ?_,prepend _ _ _ _ ?_ ?_,?_,?_⟩
  · unfold X;omega
  · unfold X;rw [eq];exact i
  · unfold Y;omega
  · unfold Y;rw [eq];exact j
  · unfold W;omega
  · unfold W;rw [eq];exact k
  · unfold source
    rw [show Y (b*m) a b (3*m+q)=X (b*m) a+step (b*m) b (3*m+q) by unfold Y X step;omega,
      Nat.mul_add,Nat.add_assoc]
  · unfold source SiblingHub.S
    rw [Nat.mul_add 4,Nat.mul_left_comm 4 (2^t),
        show 4*W (b*m) a d=X (b*m) a+(far (b*m) d-1) by unfold W X far;omega,Nat.mul_add (2^t)]
    omega
#print axioms paid
end WordTriples
