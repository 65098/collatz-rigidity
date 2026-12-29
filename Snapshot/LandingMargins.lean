import TriplePhase
namespace LandingMargins
open LandingLift OddCharge SiblingHub TripleAverage

noncomputable def flag (b t : Nat) : Nat := by
  classical
  exact if Hits 8 t b then 1 else 0

theorem flagSpec (b x : Nat) : flag b x ≤ 1 ∧ (flag b x=1 ↔ Hits 8 x b) := by
  unfold flag;split <;> simp_all

-- Rational prefix bounds, with an adjustable one-unit error and a fixed lower density.
def Margin (b K : Nat) :=
  ∀ u : Nat, 0<u → ∀ v C : Nat, ∃ P Q J : Nat, 0<Q ∧ C≤P ∧ Q≤K*(P-C) ∧
    ∀ n≥J, P*n ≤ Q*bill (fun i => flag b (u*i+v)) n ∧
      Q*bill (fun i => flag b (u*i+v)) n ≤ (P+1)*n

theorem slide (b K u v C : Nat) (h : Margin b K) (pu : 0<u) :
    ∃ J, ∀ m s : Nat, J≤s → s≤C*m →
      m≤K*bill (fun i => flag b (u*(i+s)+v)) m := by
  obtain ⟨P,Q,J,p,c,g,a⟩ := h u pu v C
  refine ⟨J,?_⟩
  intro m s hs he
  have t := (a (s+m) (by omega)).1
  have w := (a s hs).2
  rw [block,Nat.mul_add,Nat.mul_add] at t
  rw [Nat.succ_mul] at w
  apply Nat.le_of_mul_le_mul_left _ p
  have l := Nat.mul_le_mul_right m g
  rw [Nat.mul_assoc,Nat.sub_mul] at l
  have x : P*m-C*m ≤ Q*bill (fun i => flag b (u*(i+s)+v)) m := by omega
  rw [Nat.mul_left_comm Q K]
  exact Nat.le_trans l (Nat.mul_le_mul_left _ x)

theorem uniform (b K u v C t F : Nat) (h : Margin b K) (pu : 0<u) :
    ∃ J, ∀ a<t, ∀ m s : Nat, J≤s → s≤C*m →
      m≤K*bill (fun i => flag b (u*(i+s)+(v*a+F))) m := by
  induction t with
  | zero => exact ⟨0,by intro a ha;omega⟩
  | succ t ih =>
    obtain ⟨j,e⟩ := ih
    obtain ⟨k,g⟩ := slide b K u (v*t+F) C h pu
    refine ⟨j+k,?_⟩
    intro a ha m s ms z
    by_cases q : a=t
    · subst a;exact g m s (by omega) z
    exact e a (by omega) m s (by omega) z

noncomputable def A (l a : Nat) := flag 5 (U l a)
noncomputable def B (l b m a q : Nat) := flag 7 (V l a b (3*m+q))
noncomputable def C (l a d : Nat) := flag 8 (R l a d)


noncomputable def FA (D F l a : Nat) := flag 5 (D*(24*l+a)+F)
noncomputable def FB (D F l b m a q : Nat) := flag 7 (D*(24*l+a+b*(3*m+q))+F)
noncomputable def FC (E F l a d : Nat) := flag 8 (E*(120*l+a+d)+F)

theorem generic (D E F : Nat) (pd : 0<D) (pe : 0<E) (P Q R' r b : Nat) (pr : 0<r) (pb : 0<b)
    (x : Margin 5 P) (y : Margin 7 Q) (z : Margin 8 R') :
    ∃ J, ∀ m≥J, let n := b*m; let l := r*n
      ∃ q<m, ∃ d<n, n ≤ (P*Q*R')*score (FA D F l) (FB D F l b m) (FC E F l) n q d := by
  obtain ⟨j,h⟩ := slide 5 P D F (24*r) x pd
  obtain ⟨k,g⟩ := uniform 7 Q (D*b) D (24*r+4) b F y (Nat.mul_pos pd pb)
  obtain ⟨t,e⟩ := slide 8 R' E F (120*r+1) z pe
  refine ⟨j+k+t+1,?_⟩
  intro m hm
  let n := b*m
  let l := r*n
  have mn : m≤n := by unfold n;simpa using Nat.mul_le_mul_right m pb
  have nl : n≤l := by unfold l;simpa using Nat.mul_le_mul_right n pr
  apply mass _ _ _ _ _ _ _ _ (show 0<n by omega) (by omega)
  · have w := h n (24*l) (by omega) (by unfold l;rw [Nat.mul_assoc];omega)
    have eq : (fun i => flag 5 (D*(i+24*l)+F)) = FA D F l := by funext a; unfold FA;rw [Nat.add_comm a]
    rw [eq] at w;exact w
  · intro a ha
    change a<n at ha
    have p : a/b<m := (Nat.div_lt_iff_lt_mul pb).mpr (by rw [Nat.mul_comm];exact ha)
    let s := 24*r*m+3*m+a/b
    have w := g (a%b) (Nat.mod_lt a pb) m s (by unfold s;exact Nat.le_trans (show k≤3*m by omega) (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)))
      (by unfold s;rw [Nat.add_mul];omega)
    have eq : (fun i => flag 7 (D*b*(i+s)+(D*(a%b)+F))) = FB D F l b m a := by
      funext i
      unfold FB
      have f : b*(i+s)+a%b = 24*l+a+b*(3*m+i) := by
        unfold s l n
        rw [Nat.mul_add b i,Nat.mul_add b _ (a/b),Nat.mul_add b _ (3*m),Nat.mul_add b (3*m),
          show b*(24*r*m)=24*(r*(b*m)) by ac_rfl]
        have := Nat.mod_add_div a b
        omega
      rw [Nat.mul_assoc,← Nat.add_assoc,← Nat.mul_add,f]
    rw [eq] at w
    exact w
  · intro a ha
    change a<n at ha
    have w := e n (120*l+a) (by omega) (by rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc];omega)
    have eq : (fun i => flag 8 (E*(i+(120*l+a))+F)) = FC E F l a := by funext d; unfold FC;rw [Nat.add_comm d]
    rw [eq] at w;exact w

theorem selectEvery (P Q R' r b : Nat) (pr : 0<r) (pb : 0<b)
    (x : Margin 5 P) (y : Margin 7 Q) (z : Margin 8 R') :
    ∃ J, ∀ m≥J, let n := b*m; let l := r*n
      ∃ q<m, ∃ d<n, n ≤ (P*Q*R')*score (A l) (B l b m) (C l) n q d :=
  generic 36 9 1 (by decide) (by decide) P Q R' r b pr pb x y z
#print axioms selectEvery
end LandingMargins
