-- Lean 4.30.0-rc2. Keep the relative and absolute clocks in the same witness.
import StripPull
namespace StripSource
open StripPull StripLines StripFiber StripIntercept FixedClock StripClock
open StripClockCost IslandPortPhase IslandLadderLog IslandRestart GuardClockReuse
open Clock24 CrossScale Classical
noncomputable section

def Series (h n : ℕ) (T : Finset (ℕ × ℕ)) :=
  ∃ i d a b : ℕ, ∃ ε c : ℤ, (ε=1 ∨ ε= -1) ∧ i+d≤6*h ∧ d≤span h ∧ 3^b≤2^(d+1) ∧
    (∀ Y, odds Y d=b → c≠offset Y d) ∧
    ∀ p∈T, intercept d b p.1 p.2=c ∧
    ∃ x X : ℕ, (X:ℤ)-x=ε ∧ min x X < 2*2^h ∧ keep h (min x X) ∧
    Link (h-n) i d a b x X p.1 p.2 ∧
    offset X (i+d)-3^b*offset x i=2^i*c-3^(a+b)*ε

theorem order {D x y i j : ℕ} (g : First D x i) (f : First D y j)
    (l : i≤j) : odds x i≤odds y j := by
  have u := (g.1.trans (Nat.pow_le_pow_right (by decide : 0<2) l)).trans (IslandLadder.before f)
  by_contra! e
  have z := Nat.mul_le_mul_right (2^D) (Nat.pow_le_pow_right (by decide : 0<3) e)
  rw [pow_succ,mul_right_comm] at z
  have : 0<3^odds y j*2^D := by positivity
  omega

theorem form {D x y i j : ℕ} (g : First D x i) (f : First D y j)
    (l : i≤j) : 3^(odds y j-odds x i)≤2^(j-i+1) ∧
      scale D y j*2^(j-i)=scale D x i*3^(odds y j-odds x i) := by
  have e := order g f l
  constructor
  · apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<3^odds x i*2^D)
    rw [mul_right_comm,← pow_add,Nat.add_sub_of_le e]
    apply f.1.trans
    have q := Nat.mul_le_mul_right (2^(j-i)) (IslandLadder.before g)
    rw [← pow_add,Nat.add_sub_of_le l,mul_assoc 2,mul_comm 2, mul_assoc,← pow_succ] at q
    exact q
  · unfold scale
    field_simp
    rw [show (2:ℝ)^j=2^i*2^(j-i) by rw [← pow_add,Nat.add_sub_of_le l],
      show (3:ℝ)^odds y j=3^odds x i*3^(odds y j-odds x i) by rw [← pow_add,Nat.add_sub_of_le e]]
    ring

theorem fixed {h n I : ℕ} {S : Finset (ℕ × ℕ)} {t : Tag} {a : ℝ}
    (l : Fits h n) (u : t∈palette h) (m : Aligned h n S) (z : S.Nonempty)
    (v : ∀ p∈S, AtTime h n p t a I) :
    ∃ T ⊆ S, S.card≤2^(span h+1)*T.card ∧ Pencil h n T ∧
      (Series h n T ∨ Series h n (T.image Prod.swap)) := by
  have F (p) (g : p∈S) := FixedClock.onLine (v p g)
  have G (p) (g : p∈S) := conflict (F p g)
  have sub {T : Finset (ℕ × ℕ)} (j : T ⊆ S) : Aligned h n T := by
    obtain ⟨⟨g,p,q⟩,o,b,bt,x,jj,k,w⟩ := m
    exact ⟨⟨fun x w => g _ (j w),p.mono j,q.mono j⟩,
      fun x w y c => o x (j w) y (j c),b,bt,x,jj,k,fun x g => w x (j g)⟩
  have J {A B : ℕ} (e : a*(B:ℝ)=(A:ℝ)) (j : 0<B) (i : B≤2^(span h+1)) :
      ∃ T ⊆ S, S.card ≤ 2^(span h+1)*T.card ∧
      ∃ p∈T, ∀ q∈T, B*q.2+A*p.1=B*p.2+A*q.1 := by
    obtain ⟨T,hT,_,nc,p,lP,bP⟩ := MatchingClass.extract m.1 z
      (fun x => (⟨x.1%B,Nat.mod_lt _ j⟩:Fin B))
    exact ⟨T,hT,nc.trans (Nat.mul_le_mul_right _ i),p,lP,fun x g =>
      straight (F x (hT g)) (F p (hT lP)) e (congrArg Fin.val (bP x g))⟩
  obtain ⟨e,r⟩ := z
  obtain ⟨y,U,_,_,lI,lJ,E,L,R,_,A,_⟩ := v e r
  have D := E.2.2.1
  have H := L.2.2.1
  have := l.2.2
  have eq : h-(n+step h)+step h=h-n := by omega
  simp only [eq,Nat.add_zero] at D H
  have b : 0<scale (h-n) y I := by have := IslandPortPhase.size D;linarith
  have g := Finset.mem_range.mp (Finset.mem_product.mp u).1
  have data (p) (q : p∈S) : ∃ x, x<2*2^h ∧ keep h x ∧ First (h-n) x I ∧
      First (h-n) (x+1) U ∧ run x I=p.1 ∧ run (x+1) U=p.2 := by
    obtain ⟨x,j,s,c,_,_,M,N,Z,_⟩ := v _ q
    have : j=U := by omega
    subst j
    exact ⟨x,s,c,by simpa only [eq,Nat.add_zero] using M.2.2.1,
      by simpa only [eq] using N.2.2.1,M.2.2.2,N.2.2.2⟩
  have sp : 0<span h := by unfold span;omega
  rcases le_total I U with f|f
  · let d := U-I
    let B := odds (y+1) U - odds y I
    have w := order D H f
    have k : d≤span h := by unfold d;omega
    obtain ⟨o,S1⟩ := form D H f
    have bb : a*((2^d:ℕ):ℝ)=((3^B:ℕ):ℝ) := by
      push_cast;rw [A,factor,div_mul_eq_mul_div,div_eq_iff b.ne',mul_comm _ (scale _ _ _)]
      exact S1
    obtain ⟨T,j,V,p,i,Q⟩ := J bb (by positivity) (Nat.pow_le_pow_right (by decide) (by omega))
    have val : valid d B p T := certify i (fun _ s => G _ (j s)) Q
    refine ⟨T,j,V,⟨sub j,p,i,d,B,k,o,.inl val⟩,.inl
      ⟨I,d,odds y I,B,1,intercept d B p.1 p.2,.inl rfl,by unfold d;omega,k,o,
        fun Y u => clean (G _ (j i)) Y u,?_⟩⟩
    intro x r
    have e1 : intercept d B x.1 x.2=intercept d B p.1 p.2 := line (Q x r)
    obtain ⟨X,l,c,M,N,s,t⟩ := data _ (j r)
    have P : Link (h-n) I d (odds y I) B X (X+1) x.1 x.2 := by
      refine ⟨M,?_,s,?_,JointClock.unique M D,?_⟩ <;>
        rw [show I+d=U by unfold d;omega]
      · exact N
      · exact t
      rw [JointClock.unique N H];unfold B;omega
    refine ⟨e1,X,X+1,by omega,by simpa using l,by simpa using c,P,?_⟩
    rw [pull P,e1,show ((X+1:ℕ):ℤ)-X=1 by omega]
  let d := I-U
  let B := odds y I - odds (y+1) U
  have w := order H D f
  have k : d≤span h := by unfold d;omega
  obtain ⟨o,S1⟩ := form H D f
  have bb : a*((3^B:ℕ):ℝ)=((2^d:ℕ):ℝ) := by
    push_cast;rw [A,factor,div_mul_eq_mul_div,div_eq_iff b.ne',mul_comm _ (scale _ _ _)]
    exact S1.symm
  obtain ⟨T,j,V,p,i,Q⟩ := J bb (by positivity)
    (o.trans (Nat.pow_le_pow_right (by decide) (by unfold d at k;omega)))
  have W (x) (r : x∈T) : sameLine d B x.2 x.1 p.2 p.1 := by
    have v : 3^B*x.2+2^d*p.1=3^B*p.2+2^d*x.1 := Q x r
    unfold sameLine;omega
  have val : valid d B p.swap (T.image Prod.swap) := by
    apply certify (Finset.mem_image_of_mem _ i)
    · intro x r
      obtain ⟨X,a,rfl⟩ := Finset.mem_image.mp r
      exact fun z => G X (j a) z.symm
    intro x r
    obtain ⟨X,a,rfl⟩ := Finset.mem_image.mp r
    exact W X a
  refine ⟨T,j,V,⟨sub j,p,i,d,B,k,o,.inr val⟩,.inr
    ⟨U,d,odds (y+1) U,B,-1,intercept d B p.2 p.1,.inr rfl,by unfold d;omega,k,o,
      fun Y u => clean (fun f => G _ (j i) f.symm) Y u,?_⟩⟩
  intro X rr
  obtain ⟨x,r,rfl⟩ := Finset.mem_image.mp rr
  have e1 := line (W x r)
  obtain ⟨Y,l,c,M,N,s,t⟩ := data _ (j r)
  have P : Link (h-n) U d (odds (y+1) U) B (Y+1) Y x.2 x.1 := by
    refine ⟨N,?_,t,?_,JointClock.unique N H,?_⟩ <;>
      rw [show U+d=I by unfold d;omega]
    · exact M
    · exact s
    rw [JointClock.unique M D];unfold B;omega
  refine ⟨e1,Y+1,Y,by omega,by simpa using l,by simpa using c,P,?_⟩
  rw [pull P,e1,show (Y:ℤ)-((Y+1:ℕ):ℤ)= -1 by omega]
#print axioms fixed
end
end StripSource
