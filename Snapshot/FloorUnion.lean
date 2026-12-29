import Proofs.AntichainMass
import Proofs.ClockResidue
import Proofs.ReachSupport
import Proofs.CentralSupport
namespace FloorUnion
open CrossScale Clock24 WordCover OddCharge TripleAverage HubVariance
open Classical

theorem least {P : Nat → Prop} (h : ∃ i, P i) : ∃ i, P i ∧ ∀ j, P j → i≤j := by
  obtain ⟨i,p⟩ := h
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases q : ∃ j, j<i ∧ P j
    · obtain ⟨j,l,r⟩ := q
      exact ih j l r
    · exact ⟨i,p,fun j r => Nat.le_of_not_lt (fun l => q ⟨j,l,r⟩)⟩

def Below (Y x : Nat) := ∃ y<Y, ∃ i, run y i=x
def First (y i : Nat) :=
  (∀ z j, run z j=run y i → y≤z) ∧ (∀ j, run y j=run y i → i≤j)

theorem selectFirst {Y x : Nat} (h : Below Y x) :
    ∃ y<Y, ∃ i, run y i=x ∧ First y i := by
  obtain ⟨a,l,p⟩ := h
  obtain ⟨y,g,m⟩ := least (P:=fun z => ∃ j, run z j=x) ⟨a,p⟩
  obtain ⟨i,r,t⟩ := least g
  exact ⟨y,Nat.lt_of_le_of_lt (m a p) l,i,r,
    fun z j e => m z ⟨j,e.trans r⟩,fun j e => t j (e.trans r)⟩

theorem earlier {y i j : Nat} (p : First y j) (a : i≤j) : First y i := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le a
  constructor
  · intro z u e
    apply p.1 z (u+k)
    rw [shifted,e,← shifted]
  · intro u e
    have h := p.2 (u+k) (by rw [shifted,e,← shifted])
    omega

theorem terminal {y i j n : Nat} (a : First y i) (b : First y j)
    (c : ¬First y (i+n)) (d : ¬First y (j+n))
    (e : i%n=j%n) : i=j := by
  have u : j<i+n := Nat.lt_of_not_ge (fun l => c (earlier b l))
  have v : i<j+n := Nat.lt_of_not_ge (fun l => d (earlier a l))
  have m := Nat.mod_add_div i n
  have k := Nat.mod_add_div j n
  rcases Nat.lt_trichotomy (i/n) (j/n) with lt|eq|gt
  · have h := Nat.mul_le_mul_left n lt
    change n*(i/n+1) ≤ _ at h
    rw [Nat.mul_succ] at h
    omega
  · rw [eq] at m;omega
  · have h := Nat.mul_le_mul_left n gt
    change n*(j/n+1) ≤ _ at h
    rw [Nat.mul_succ] at h
    omega

theorem inject {y z i j n : Nat} (a : First y (i+n)) (b : First z (j+n))
    (e : run y (i+n)=run z (j+n)) : run y i=run z j := by
  have t := Nat.le_antisymm (a.1 z _ e.symm) (b.1 y _ e)
  subst z
  have q := a.2 _ e.symm
  have r := b.2 _ e
  rw [show i=j by omega]

theorem cover (P : Nat → Prop) (R : Nat → Nat → Prop) (N m : Nat)
    (a : ∀ i<N, P i → ∃ j<m, R j i) (b : ∀ j<m, ∀ i<N, ∀ k<N, R j i → R j k → i=k) :
    bill (fun i => bit (P i)) N ≤ m := by
  have h : bill (fun i => bit (P i)) N ≤ bill (fun i => bill (fun j => bit (R j i)) m) N := by
    apply HubVariance.mono
    intro i l
    by_cases p : P i
    · obtain ⟨j,g,t⟩ := a i l p
      clear a b
      simp only [bit,if_pos p]
      induction m with
      | zero => omega
      | succ m ih =>
        rw [bill]
        by_cases w : j=m
        · subst j; simp [t]
        · have z := ih (by omega)
          omega
    · simp [bit,p]
  rw [swap (fun i j => bit (R j i))] at h
  apply Nat.le_trans h
  have q : bill (fun _ => 1) m = m := by
    clear a b h
    induction m with
    | zero => rfl
    | succ m ih => rw [bill,ih]
  exact Nat.le_trans (HubVariance.mono _ _ m (fun j l => CollatzResearch.exclusiveBill _ N (b j l))) (Nat.le_of_eq q)

def Token (x n R j : Nat) : Prop :=
  (j<R ∧ ∃ y i, run y i=x ∧ First y (i+n) ∧ run x n=j) ∨
  (∃ y i, run y i=x ∧ First y i ∧ ¬First y (i+n) ∧ j=R+y*n+i%n)

theorem unique {x v n R j : Nat} (p : Token x n R j) (q : Token v n R j) : x=v := by
  rcases p with ⟨l,y,i,r,a,b⟩|⟨y,i,r,a,b,c⟩ <;>
    rcases q with ⟨t,z,u,g,h,e⟩|⟨z,u,g,h,e,f⟩
  · rw [← r,← g]
    exact inject a h (by rw [shifted,shifted z,r,g,b,e])
  · omega
  · omega
  · have hn : 0<n := by
      apply Nat.lt_of_not_ge
      intro w
      apply b
      simpa [show n=0 by omega] using a
    have m := Nat.mod_lt i hn
    have k := Nat.mod_lt u hn
    have yz : y=z := by
      rcases Nat.lt_trichotomy y z with lt|eq|gt
      · have w := Nat.mul_le_mul_right n (show y+1≤z from lt)
        rw [Nat.succ_mul] at w;omega
      · exact eq
      · have w := Nat.mul_le_mul_right n (show z+1≤y from gt)
        rw [Nat.succ_mul] at w;omega
    subst z
    have eq := terminal a h b e (by omega)
    rw [← r,← g,eq]

theorem image (Y b N n R : Nat) :
    bill (fun i => bit (Below Y (b+i) ∧ run (b+i) n < R)) N ≤ R+Y*n := by
  apply cover _ (fun j i => Token (b+i) n R j)
  · intro i _ h
    obtain ⟨y,l,u,r,f⟩ := selectFirst h.1
    by_cases a : First y (u+n)
    · exact ⟨_,Nat.lt_of_lt_of_le h.2 (Nat.le_add_right _ _),.inl ⟨h.2,y,u,r,a,rfl⟩⟩
    · have hn : 0<n := by
        apply Nat.lt_of_not_ge
        intro w
        apply a
        simpa [show n=0 by omega] using f
      have w := Nat.mul_le_mul_right n (show y+1≤Y from l)
      rw [Nat.succ_mul] at w
      have := Nat.mod_lt u hn
      exact ⟨R+y*n+u%n,by omega,.inr ⟨y,u,r,f,a,rfl⟩⟩
  · intro j _ i _ k _ p q
    exact Nat.add_left_cancel (unique p q)

noncomputable def small (Y d : Nat) := FoldShell.sum (fun x => bit (Below Y x)) (2^d) (2^d)
def radius (d k : Nat) := 3^(5*k)*2^(d+1-9*k)

theorem tail (k d : Nat) (g : 9*k≤d) :
    20^k * FoldShell.sum (fun x => bit (5*k≤odds x (9*k))) (2^d) (2^d) ≤
    19^k * 2^d := by
  have h (b q : Nat) :
      20^k * FoldShell.sum (fun x => bit (5*k≤odds x (9*k))) b (q*2^(9*k)) ≤
      19^k * (q*2^(9*k)) := by
    induction q with
    | zero => simp [FoldShell.sum,bill]
    | succ q ih =>
      rw [Nat.succ_mul q,FoldShell.join,Nat.mul_add,Nat.mul_add]
      exact Nat.add_le_add ih (ReachSupport.ninths _ _ _ (.inr fun _ e => e))
  simpa only [← Nat.pow_add,Nat.sub_add_cancel g] using h (2^d) (2^(d-9*k))

theorem sparse (Y k d : Nat) (g : 9*k≤d) :
    20^k * small Y d ≤ 20^k*(radius d k+Y*(9*k)) + 19^k*2^d := by
  have m := image Y (2^d) (2^d) (9*k) (radius d k)
  apply Nat.le_trans _ (Nat.add_le_add (Nat.mul_le_mul_left _ m) (tail k d g))
  rw [← Nat.mul_add]
  apply Nat.mul_le_mul_left
  unfold small FoldShell.sum
  rw [← TripleAverage.add]
  apply HubVariance.mono
  intro i hi
  by_cases h : 5*k≤odds (2^d+i) (9*k)
  · simp [bit,h];split <;> omega
  · have v : 2^d+i<2^(9*k)*2^(d+1-9*k) := by
      rw [← Nat.pow_add,Nat.add_sub_of_le (by omega),Nat.pow_succ];omega
    have a := ClockResidue.blockBound _ _ _ v
    have r : run (2^d+i) (9*k)<radius d k :=
      Nat.lt_of_lt_of_le a (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<3) (by omega)))
    simp [r]
#print axioms image
#print axioms sparse
end FloorUnion
