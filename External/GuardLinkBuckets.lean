-- Lean 4.30.0-rc2. Joint bin restriction before landing; no charge per clock or word.
import GuardLinkAdjacency
namespace GuardLinkBuckets
open GuardLinkTernary GuardLinkRestart GuardLinkTwinKeys GuardDualTable GuardLinkFan
open GuardLinkAdjacency CrossScale Clock24 IslandRestart Finset Classical
noncomputable section
variable {n : ℕ} {F : Data n} {j r k : Fin (n+1)} {L R : Finset ℕ} {z v : ℕ}
def bins (n d y m s c : ℕ) := (keys y m s d).image (bucket n d y m s c)
def meet (A B : Finset ℕ) := A.filter fun i => ∃ j∈B,i ≤ j + 1 ∧ j ≤ i + 1
def admits (n d x i : ℕ) := ∃ w, x≤w ∧ w≤x+width n d ∧ i=w/width n d
theorem project {m x c d y s : ℕ} (r : run (x+c) m=y) (o : odds (x+c) m=s)
    (u : Hit d (x+c) m) (l : m≤cap n) :
    ∃ i∈bins n d y m s c, admits n d x i := by
  obtain ⟨t,b,h⟩ := existsFirst u
  obtain ⟨p,q⟩ := close b r o h.2 l
  exact ⟨_,mem_image_of_mem _ (GuardLinkTwinKeys.member b r o h),_,p,q,rfl⟩
theorem neighbor {d x i j : ℕ} (p : admits n d x i) (q : admits n d x j) : i≤j+1 := by
  obtain ⟨w,_,e,rfl⟩ := p
  obtain ⟨v,t,_,rfl⟩ := q
  have b : 0<width n d := by unfold width;positivity
  exact (Nat.div_le_div_right (c:=width n d) (show w≤v+width n d by omega)).trans
    (Nat.add_div_right _ b).le
theorem tight {d x y i : ℕ} (p : admits n d x i) (q : admits n d y i) : x≤y+cap n*2^d := by
  obtain ⟨w,l,_,rfl⟩ := p
  obtain ⟨v,_,e,t⟩ := q
  have b := Nat.mod_add_div w (width n d)
  rw [t] at b
  have := Nat.mod_add_div v (width n d)
  have := Nat.mod_lt w (show 0<width n d by unfold width;positivity)
  rw [show cap n*2^d=2*width n d by unfold cap width;ring]
  omega
def left (F : Data n) (r k : Fin (n+1)) :=
  bins n (depth n (F.h k)) (F.z r) (F.m r) (o F r) 0
def right (F : Data n) (r k : Fin (n+1)) :=
  bins n (depth n (F.h k)) (F.v r) (F.t r) (GuardDualTable.p F r) 1
theorem pair (a : 2^128≤n) (l : F.h k<F.h r) (d : Ok F)
    {P : Port n} (h : Chosen F j r k L R z v P) :
    (∃ i∈left F r k, admits n (depth n (F.h k)) (src P) i) ∧
    (∃ i∈right F r k, admits n (depth n (F.h k)) (src P) i) := by
  obtain ⟨A,K,M,_,T⟩ := GuardLinkSuffix.labels h h.2.1
  have Z := StripTriStamp.determine (by omega) A d M T (congrArg Prod.snd h.2.2.1.2.2.2.2.1)
  have i : (P.D P.i).m P.b=F.m r := congrArg (fun x : StripTriStamp.Tag => x.1.1.1) T
  have e : o (P.D P.i) P.b=o F r := congrArg (fun x : StripTriStamp.Tag => x.1.1.2) T
  have t : (P.D P.i).t P.b=F.t r := congrArg (fun x : StripTriStamp.Tag => x.1.2.1) T
  have f : GuardDualTable.p (P.D P.i) P.b=GuardDualTable.p F r :=
    congrArg (fun x : StripTriStamp.Tag => x.1.2.2) T
  obtain ⟨U,V⟩ := reaches (k:=P.c) (j:=P.b) A (by omega)
  unfold left right
  rw [←i,←t,←K]
  exact ⟨project ((A.2 _).2.2.1.1.trans Z.1) e U
    ((A.2 _).2.2.2.2.1.trans (Nat.mul_le_mul_left _ (A.2 _).1.2)),
    project ((A.2 _).2.2.2.1.1.trans Z.2) f V
    ((A.2 _).2.2.2.2.2.1.trans (Nat.mul_le_mul_left _ (A.2 _).1.2))⟩
theorem joint (a : 2^128≤n) (l : F.h k<F.h r) (d : Ok F)
    {V : Finset ℕ} {D : ℕ → Port n} (h : ∀ v∈V, Chosen F j r k L R z v (D v)) :
    V.card≤min (meet (left F r k) (right F r k)).card (meet (right F r k) (left F r k)).card := by
  have bound (A B : Finset ℕ)
      (g : ∀ v∈V, (∃ i∈A, admits n (depth n (F.h k)) (src (D v)) i) ∧
        (∃ i∈B, admits n (depth n (F.h k)) (src (D v)) i)) : V.card≤(meet A B).card := by
    choose! I H using fun v p => (g v p).1
    apply card_le_card_of_injOn I
    · intro v p
      obtain ⟨i,t,q⟩ := (g v p).2
      exact mem_filter.mpr ⟨(H v p).1,i,t,neighbor (H v p).2 q,neighbor q (H v p).2⟩
    intro v p w q e
    obtain ⟨C,K,M,T,_⟩ := GuardLinkSuffix.labels (h v p) (h v p).2.1
    obtain ⟨B,J,N,U,_⟩ := GuardLinkSuffix.labels (h w q) (h w q).2.1
    have s := (H v p).2
    have t := (H w q).2
    rw [e,←K] at s
    rw [←K] at t
    have Z := force (j:=(D v).b) (J:=(D w).b) a C B (by omega) (by omega)
      (K.trans J.symm) (T.trans U.symm) (tight s t) (tight t s)
    exact (h v p).2.2.2.2.1.symm.trans (Z.trans (h w q).2.2.2.2.1)
  exact le_min (bound _ _ (fun v p => pair a l d (h v p)))
    (bound _ _ (fun v p => (pair a l d (h v p)).symm))
#print axioms joint
end
end GuardLinkBuckets
