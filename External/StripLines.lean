-- Lean 4.30.0-rc2. Large monotone submatchings on one exact rounded affine graph.
import StripTiles
import ScaleFloor
namespace StripLines
open StripClock StripClockCost IslandPortCharge IslandPortPhase
open IslandLadderLog GuardClockReuse GuardClockThin ScaleMatching
open Classical
noncomputable section

abbrev Tag := ℕ × ℕ × ℕ
def palette (h : ℕ) := (Finset.range (2*span h)) ×ˢ
    ((Finset.range 2) ×ˢ (Finset.range (12*step h+5)))
def lossFactor (h : ℕ) := 2*span h*(2*(12*step h+5))
def OnLine (h n : ℕ) (p : ℕ × ℕ) (t : Tag) (a : ℝ) :=
  ∃ x i j, x<2*2^h ∧ keep h x ∧ i≤6*h ∧ j≤6*h ∧
    Cell h (step h) (h-(n+step h)) ((h-n).sqrt^2) 0 p.1 i x ∧
    Cell h (step h) (h-(n+step h)) ((h-n).sqrt^2) 1 p.2 j x ∧
    i+span h=t.1+j ∧
    (scale (h-n) x i ≤ scale (h-n) (x+1) j ↔ t.2.1=1) ∧
    a=factor (h-n) x i j ∧
    (t.2.2:ℝ)≤p.2-a*p.1+(6*step h+2:ℝ) ∧
    (p.2:ℝ)-a*p.1+(6*step h+2:ℝ)<t.2.2+1

theorem tag {h n : ℕ} {p : ℕ × ℕ} (l : Fits h n) (e : ThinEdge h n p.1 p.2) :
    ∃ t∈palette h, ∃ a : ℝ, OnLine h n p t a := by
  obtain ⟨x,u,g,⟨i,b,r⟩,⟨j,c,s⟩,_⟩ := e
  have w := l.2.1
  have q := l.2.2
  have m : 0<step h := Nat.mul_pos (by decide : 0<32768) (Nat.succ_pos _)
  have X := place m r.2.1 (fun f => g.2 (.inl f)) (by omega) r.2.2.1
  have Y := place m s.2.1 (fun f => g.2 (.inr f)) (by omega) s.2.2.1
  have J := gap X Y
  have I := gap Y X
  have z := fit (by omega) m l.1.2 r s
  rw [show h-(n+step h)+step h=h-n by omega,abs_le] at z
  let a := factor (h-n) x i j
  let B : ℝ := p.2-a*p.1+(6*step h+2:ℝ)
  have N : 0≤B := by unfold B a;linarith
  have A : ⌊B⌋₊<12*step h+5 := by
    rw [Nat.floor_lt N];push_cast;unfold B a;linarith
  let P := scale (h-n) x i ≤ scale (h-n) (x+1) j
  refine ⟨(i+span h-j,if P then 1 else 0,⌊B⌋₊),?_,a,x,i,j,u,g,b,c,r,s,?_,?_,
     rfl,Nat.floor_le N,Nat.lt_floor_add_one B⟩
  · simp only [palette,Finset.mem_product,Finset.mem_range]
    exact ⟨by omega,by split <;> decide,A⟩
  · dsimp only;omega
  · change P ↔ (if P then (1:ℕ) else 0)=1
    simp

theorem slope {h n : ℕ} {p q : ℕ × ℕ} {t : Tag} {a b : ℝ}
    (l : Fits h n) (x : OnLine h n p t a) (y : OnLine h n q t b) :
    a=b ∧ 1/2≤a ∧ a≤2 := by
  obtain ⟨x,i,j,_,_,_,_,e,f,u,v,rfl,_⟩ := x
  obtain ⟨y,I,J,_,_,_,_,g,r,U,V,rfl,_⟩ := y
  have z := l.2.2
  have s := e.2.2.1
  have m := f.2.2.1
  have S := g.2.2.1
  have M := r.2.2.1
  simp only [Nat.add_zero,show h-(n+step h)+step h=h-n by omega] at s m S M
  refine ⟨rigid s m S M (by omega) (v.trans V.symm),?_⟩
  have b := size s
  have c := size m
  unfold factor
  exact ⟨(le_div_iff₀ (by linarith)).mpr (by linarith),
    (div_le_iff₀ (by linarith)).mpr (by linarith)⟩

theorem ordered {h n : ℕ} {p q : ℕ × ℕ} {t : Tag} {a : ℝ}
    (x : OnLine h n p t a) (y : OnLine h n q t a) (v : 0≤a)
    (l : p.1<q.1) (u : p.2≠q.2) : p.2<q.2 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,s⟩ := x
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,m,_⟩ := y
  by_contra! e
  have f : (q.2:ℝ)+1≤p.2 := by exact_mod_cast (by omega : q.2+1≤p.2)
  linarith [mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr l.le) v]

def Aligned (h n : ℕ) (B : Finset (ℕ × ℕ)) :=
    Matching h n B ∧ (∀ p∈B, ∀ q∈B, p.1<q.1 → p.2<q.2) ∧
    ∃ t∈palette h, ∃ a : ℝ, 1/2≤a ∧ a≤2 ∧ ∀ p∈B, OnLine h n p t a

theorem select {h n : ℕ} {S : Finset (ℕ × ℕ)} (l : Fits h n) (e : Matching h n S) :
    ∃ B ⊆ S, Aligned h n B ∧ S.card ≤ lossFactor h * B.card := by
  let F (t : Tag) := S.filter (fun p => ∃ a, OnLine h n p t a)
  have ne : (palette h).Nonempty := by
    refine ⟨(0,0,0),?_⟩
    simp [palette,span]
  obtain ⟨t,m,v⟩ := Finset.exists_max_image (palette h) (fun i => (F i).card) ne
  have z : S ⊆ (palette h).biUnion F := by
    intro p a
    obtain ⟨s,w,u⟩ := tag (p:=p) l (e.1 p a)
    exact Finset.mem_biUnion.mpr ⟨s,w,Finset.mem_filter.mpr ⟨a,u⟩⟩
  have d : S.card ≤ lossFactor h * (F t).card := by
    apply (Finset.card_le_card z).trans
    apply Finset.card_biUnion_le.trans
    apply (Finset.sum_le_sum (s:=palette h) v).trans
    simp [palette,lossFactor]
  have sub : F t ⊆ S := Finset.filter_subset _ _
  have mem (p) (w : p∈F t) := (Finset.mem_filter.mp w).2
  have u : ∃ a : ℝ, 1/2≤a ∧ a≤2 ∧ ∀ p∈F t, OnLine h n p t a := by
    by_cases b : (F t).Nonempty
    · obtain ⟨p,o⟩ := b
      obtain ⟨a,y⟩ := mem p o
      refine ⟨a,(slope l y y).2.1,(slope l y y).2.2,fun q w => ?_⟩
      obtain ⟨b,g⟩ := mem q w
      rwa [(slope l y g).1]
    exact ⟨1,by norm_num,by norm_num,fun q w => (b ⟨q,w⟩).elim⟩
  refine ⟨F t,sub,⟨⟨fun p w => e.1 p (sub w),e.2.1.mono sub,e.2.2.mono sub⟩,?_,t,m,u⟩,d⟩
  obtain ⟨a,w,_,g⟩ := u
  intro p o q i j
  exact ordered (g p o) (g q i) (by linarith) j
    (fun k => j.ne (congrArg Prod.fst (e.2.2 (sub o) (sub i) k)))

#print axioms tag
#print axioms select
end
end StripLines
