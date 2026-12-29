-- Lean 4.30.0-rc2. Two-depth generalization of IslandPortPhase.rigid.
import GuardMatchBlock
import StripLines
namespace GuardMatchLines
open IslandPortPhase IslandRestart IslandLadderLog StripLines StripClock GuardMatchRows
open GuardClockReuse Clock24 Classical
noncomputable section
theorem rigid {D E x y i j m n : ℕ}
    (a : First D x i) (b : First D (x+1) j)
    (c : First E y m) (d : First E (y+1) n)
    (e : i+n=m+j)
    (f : scale D x i≤scale D (x+1) j ↔ scale E y m≤scale E (y+1) n) :
    factor D x i j=factor E y m n := by
  have w (D E u v r s : ℕ) :
      scale D u r*scale E v s =
      3^(odds u r+odds v s)*((2:ℝ)^D*2^E)/2^(r+s) := by
    unfold scale;rw [div_mul_div_comm,pow_add,pow_add];ring
  have h (u v r s : ℝ) (l : 1/2≤u ∧ u≤1) (p : 1/2≤v ∧ v≤1)
      (q : 1/2≤r ∧ r≤1) (t : 1/2≤s ∧ s≤1) (g : u≤v ↔ r≤s) :
      u*s < 3*(r*v) := by
    by_cases o : u≤v
    · nlinarith [mul_le_mul_of_nonneg_left o (by linarith : 0≤s),
        mul_le_mul_of_nonneg_right (by linarith : s<3*r).le (by linarith : 0≤v),
        mul_pos (by linarith : 0<3*r-s) (by linarith : 0<v)]
    have z := mt g.mpr o
    nlinarith [mul_le_mul_of_nonneg_left (le_of_not_ge z) (by linarith : 0≤u),
      mul_pos (by linarith : 0<3*v-u) (by linarith : 0<r)]
  have l := h _ _ _ _ (size a) (size b) (size c) (size d) f
  have p := h _ _ _ _ (size c) (size d) (size a) (size b) f.symm
  unfold factor
  rw [div_eq_div_iff (by have := size a;linarith) (by have := size c;linarith),
    mul_comm,mul_comm (scale E (y+1) n)]
  rw [w,w,mul_comm ((2:ℝ)^E) ((2:ℝ)^D),e] at l p ⊢
  let C := ((2:ℝ)^D*2^E)
  have J (u v : ℕ) (t : 3^u*C/2^(m+j)<3*(3^v*C/2^(m+j))) : u≤v := by
    by_contra! o
    rw [← mul_div_assoc,← mul_assoc (3:ℝ) (3^v),← pow_succ'] at t
    exact t.not_ge (by unfold C;gcongr <;> norm_num; omega)
  have z := Nat.le_antisymm (J _ _ l) (J _ _ p)
  rw [z]

def last (j : ℕ) := 2^(j+1)-1
def Trace (j h n : ℕ) (p : ℕ × ℕ) (t : Tag) (a : ℝ) :=
  ∃ u, OnLine h n p u a ∧ t.1+span h=u.1+span (last j) ∧ t.2=u.2

theorem fixed {h j : ℕ} (m : h∈rows j) :
    step h=step (last j) ∧ span h≤span (last j) := by
  have r := Finset.mem_Ico.mp m
  have b : h≤last j := by unfold last;omega
  have o : last j ∈ rows j := Finset.mem_Ico.mpr ⟨r.1.trans b,by unfold last;omega⟩
  have l := (logEq m).trans (logEq o).symm
  constructor
  · unfold step;rw [l]
  unfold span width StripNoise.radius
  rw [l]
  gcongr

theorem tag {h j n : ℕ} {p : ℕ × ℕ} (m : h∈rows j) (f : Fits h n)
    (g : GuardClockThin.ThinEdge h n p.1 p.2) :
    ∃ t∈palette (last j), ∃ a, Trace j h n p t a := by
  obtain ⟨u,v,a,z⟩ := StripLines.tag (p:=p) f g
  obtain ⟨e,r⟩ := fixed m
  refine ⟨(u.1+(span (last j)-span h),u.2),?_,a,u,z,by dsimp;omega,rfl⟩
  simp only [palette,Finset.mem_product,Finset.mem_range] at v ⊢
  rw [e] at v
  exact ⟨by omega,v.2⟩

theorem equal {k h H n N : ℕ} {p q : ℕ × ℕ} {t : Tag} {a b : ℝ}
    (l : Fits h n) (u : Fits H N)
    (x : Trace k h n p t a) (y : Trace k H N q t b) : a=b := by
  obtain ⟨s,⟨x,i,j,_,_,_,_,e,f,c,v,rfl,_⟩,r,d⟩ := x
  obtain ⟨S,⟨y,I,J,_,_,_,_,g,w,C,V,rfl,_⟩,R,D⟩ := y
  have := l.2.2
  have := u.2.2
  have o := e.2.2.1
  have m := f.2.2.1
  have O := g.2.2.1
  have M := w.2.2.1
  simp only [Nat.add_zero,show h-(n+step h)+step h=h-n by omega,
    show H-(N+step H)+step H=H-N by omega] at o m O M
  rw [← d] at v
  rw [← D] at V
  exact rigid o m O M (by omega) (v.trans V.symm)

def Line (j : ℕ) (t : Tag) (a : ℝ) (p : ℕ × ℕ) :=
  (t.2.2:ℝ)≤p.2-a*p.1+(6*step (last j)+2:ℝ) ∧
  (p.2:ℝ)-a*p.1+(6*step (last j)+2:ℝ)<t.2.2+1

theorem line {h j n : ℕ} {p : ℕ × ℕ} {t : Tag} {a : ℝ}
    (m : h∈rows j) (f : Fits h n) (x : Trace j h n p t a) :
    1/2≤a ∧ a≤2 ∧ Line j t a p := by
  obtain ⟨s,z,_,e⟩ := x
  have o := (StripLines.slope f z z).2
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,w⟩ := z
  unfold Line;rw [e,← (fixed m).1]
  exact ⟨o.1,o.2,w⟩

#print axioms equal
#print axioms line
end
end GuardMatchLines
