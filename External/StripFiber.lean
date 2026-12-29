-- Lean 4.30.0-rc2. From a rounded line to a single exact integer intercept.
import StripIntercept
import MatchingClass
namespace StripFiber
open StripLines StripIntercept StripClock IslandLadderLog IslandRestart
open IslandLadder IslandPortPhase GuardClockReuse Clock24 CrossScale
open Classical
noncomputable section

theorem orientation {D x y i j : ℕ} (g : First D x i) (f : First D y j)
    (l : i≤j) : ∃ b : ℕ, 3^b≤2^(j-i+1) ∧
      scale D y j*2^(j-i)=scale D x i*3^b := by
  have u := (g.1.trans (Nat.pow_le_pow_right (by decide : 0<2) l)).trans (before f)
  have v : odds x i≤odds y j := by
    by_contra! e
    have z := Nat.mul_le_mul_right (2^D) (Nat.pow_le_pow_right (by decide : 0<3) e)
    rw [pow_succ,mul_right_comm] at z
    have : 0<3^odds y j*2^D := by positivity
    omega
  refine ⟨odds y j-odds x i,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<3^odds x i*2^D)
    rw [mul_right_comm,← pow_add,Nat.add_sub_of_le v]
    apply f.1.trans
    have q := Nat.mul_le_mul_right (2^(j-i)) (before g)
    rw [← pow_add,Nat.add_sub_of_le l,mul_assoc 2,mul_comm 2, mul_assoc,← pow_succ] at q
    exact q
  · unfold scale
    field_simp
    rw [show (2:ℝ)^j=2^i*2^(j-i) by rw [← pow_add,Nat.add_sub_of_le l],
      show (3:ℝ)^odds y j=3^odds x i*3^(odds y j-odds x i) by rw [← pow_add,Nat.add_sub_of_le v]]
    ring

theorem rational {h n : ℕ} {p : ℕ × ℕ} {t : Tag} {a : ℝ}
    (l : Fits h n) (m : t∈palette h) (e : OnLine h n p t a) :
    ∃ d b : ℕ, d≤span h ∧ 3^b≤2^(d+1) ∧
      (a*2^d=3^b ∨ a*3^b=2^d) := by
  obtain ⟨x,i,j,_,_,_,_,g,f,u,_,rfl,_⟩ := e
  have j1 := l.2.2
  have A := g.2.2.1
  have B := f.2.2.1
  simp only [Nat.add_zero,show h-(n+step h)+step h=h-n by omega] at A B
  have v := Finset.mem_range.mp (Finset.mem_product.mp m).1
  have y : 0<span h := by unfold span;omega
  have z : 0<scale (h-n) x i := by have := IslandPortPhase.size A;linarith
  unfold factor
  rcases le_total i j with r|r
  · obtain ⟨b,o,s⟩ := orientation A B r
    refine ⟨j-i,b,by omega,o,Or.inl ?_⟩
    rw [div_mul_eq_mul_div,div_eq_iff z.ne',s,mul_comm]
  obtain ⟨b,o,s⟩ := orientation B A r
  refine ⟨i-j,b,by omega,o,Or.inr ?_⟩
  rw [div_mul_eq_mul_div,div_eq_iff z.ne',← s,mul_comm]

theorem straight {h n : ℕ} {p q : ℕ × ℕ} {t : Tag} {a : ℝ} {A B : ℕ}
    (x : OnLine h n p t a) (y : OnLine h n q t a)
    (m : a*(B:ℝ)=(A:ℝ)) (r : p.1%B=q.1%B) :
    B*p.2+A*q.1=B*q.2+A*p.1 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,l,u⟩ := x
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,s,w⟩ := y
  have g (v : ℕ) : (a:ℝ)*v=a*((v%B:ℕ):ℝ)+(A:ℝ)*(v/B:ℕ) := by
    have b : ((v%B:ℕ):ℝ)+(B:ℝ)*((v/B:ℕ):ℝ)=v := by exact_mod_cast Nat.mod_add_div v B
    rw [← m]
    linarith only [congrArg (fun z : ℝ => a*z) b]
  rw [g p.1,r] at l u
  rw [g q.1] at s w
  have e : p.2+A*(q.1/B)=q.2+A*(p.1/B) := by
    have b : p.2+A*(q.1/B) < q.2+A*(p.1/B)+1 := by
      apply Nat.cast_lt (α:=ℝ) |>.mp;push_cast;linarith
    have c : q.2+A*(p.1/B) < p.2+A*(q.1/B)+1 := by
      apply Nat.cast_lt (α:=ℝ) |>.mp;push_cast;linarith
    omega
  have b := Nat.mod_add_div p.1 B
  rw [r] at b
  have c := Nat.mod_add_div q.1 B
  calc
    _ = B*(p.2+A*(q.1/B))+A*(q.1%B) := by
      linarith only [congrArg (fun z : ℕ => A*z) c]
    _ = _ := by rw [e];linarith only [congrArg (fun z : ℕ => A*z) b]

theorem conflict {h n : ℕ} {p : ℕ × ℕ} {t : Tag} {a : ℝ}
    (e : OnLine h n p t a) : Different p.1 p.2 := by
  obtain ⟨x,i,j,_,g,_,_,y,z,_⟩ := e
  have m := y.2.2.2
  rw [Nat.add_zero] at m
  have L := (WordCover.reach x i).mp g.1.1.2.1
  rw [m] at L
  intro b
  apply g.1.1.2.2
  apply (WordCover.reach (x+1) j).mpr
  rw [z.2.2.2]
  exact b.mp L

def valid (d b : ℕ) (p : ℕ × ℕ) (T : Finset (ℕ × ℕ)) :=
    (∀ q∈T, sameLine d b q.1 q.2 p.1 p.2) ∧
    (∀ Y, odds Y d=b → ¬sameLine d b p.1 p.2 Y (run Y d)) ∧
    ∀ q∈T, ∀ k Y Z, sameLine d b q.1 q.2 Y Z →
        q.1%2^(d+k)=Y%2^(d+k) → ¬booked d b k Y Z

def Pencil (h n : ℕ) (T : Finset (ℕ × ℕ)) := Aligned h n T ∧
  ∃ p∈T, ∃ d b, d≤span h ∧ 3^b≤2^(d+1) ∧
    (valid d b p T ∨ valid d b p.swap (T.image Prod.swap))

theorem certify {d b : ℕ} {p : ℕ × ℕ} {T : Finset (ℕ × ℕ)}
    (l : p∈T) (g : ∀ q∈T, Different q.1 q.2)
    (m : ∀ q∈T, sameLine d b q.1 q.2 p.1 p.2) : valid d b p T :=
  ⟨m,fun i w => forbidden (g p l) i w, fun q o _ _ _ r v => excluded (g q o) r v⟩

theorem extract {h n : ℕ} {S : Finset (ℕ × ℕ)} (l : Fits h n) (z : S.Nonempty)
    (g : Aligned h n S) :
    ∃ T ⊆ S, Pencil h n T ∧ S.card ≤ 2^(span h+1)*T.card := by
  obtain ⟨m,o,t,u,a,v,w,f⟩ := g
  obtain ⟨p,s⟩ := z
  obtain ⟨d,b,q,r,c⟩ := rational l u (f p s)
  have J {A B : ℕ} (e : a*(B:ℝ)=(A:ℝ)) (j : 0<B) (i : B≤2^(span h+1)) :
      ∃ T ⊆ S, Aligned h n T ∧ S.card ≤ 2^(span h+1)*T.card ∧
      ∃ p∈T, ∀ q∈T, B*q.2+A*p.1=B*p.2+A*q.1 := by
    obtain ⟨T,hT,k,nc,p,lP,bP⟩ := MatchingClass.extract m ⟨p,s⟩
      (fun x => (⟨x.1%B,Nat.mod_lt _ j⟩:Fin B))
    refine ⟨T,hT,⟨k,fun x e y h => o x (hT e) y (hT h),t,u,a,v,w,fun x b => f x (hT b)⟩,
      nc.trans (Nat.mul_le_mul_right _ i),p,lP,fun x a => ?_⟩
    exact straight (f x (hT a)) (f p (hT lP)) e (congrArg Fin.val (bP x a))
  rcases c with c|c
  · have e : a*((2^d:ℕ):ℝ)=((3^b:ℕ):ℝ) := by push_cast;exact c
    obtain ⟨T,j,k,i,p,s,r'⟩ := J e (by positivity)
      (Nat.pow_le_pow_right (by decide) (by omega))
    exact ⟨T,j,⟨k,p,s,d,b,q,r,.inl (certify s (fun y m => conflict (f _ (j m))) r')⟩,i⟩
  have e : a*((3^b:ℕ):ℝ)=((2^d:ℕ):ℝ) := by push_cast;exact c
  obtain ⟨T,j,k,i,p,s,r'⟩ := J e (by positivity)
    (r.trans (Nat.pow_le_pow_right (by decide) (by omega)))
  refine ⟨T,j,⟨k,p,s,d,b,q,r,.inr (certify (Finset.mem_image_of_mem _ s) ?_ ?_)⟩,i⟩
  · intro y m
    obtain ⟨x,b,rfl⟩ := Finset.mem_image.mp m
    exact fun h => conflict (f x (j b)) h.symm
  intro y m
  obtain ⟨x,b,rfl⟩ := Finset.mem_image.mp m
  unfold sameLine
  simp only [Prod.fst_swap,Prod.snd_swap]
  have := r' x b;omega

#print axioms orientation
#print axioms straight
#print axioms extract
end
end StripFiber
