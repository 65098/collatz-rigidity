import IslandPortOddSix
import IslandPortDigitExclusion
import GuardRunEscape
import EightArms
import Mathlib.Tactic
namespace UniformOddSharp
open Classical IslandPortOddTags IslandPortRealMenu GuardPeelClock CrossScale Clock24 Finset

def v (s : ℕ) := (4^s-1)/3
def a (A s : ℕ) := if s%3=1 then A else A+1
def x (A s : ℕ) := (2^a A s*v s-1)/3
def ok (b s : ℕ) := s<3*b ∧ s%3≠0

theorem four (s : ℕ) : 3*v s+1=4^s := by
  have z : 0<(4:ℕ)^s := by positivity
  have h := EightArms.threeCycle s
  unfold v
  split_ifs at h <;> omega

theorem tagData {s : ℕ} (p : 0<s) :
    v s%2=1 ∧ v s%3=s%3 ∧ 3*v s+1=2^(2*s) := by
  have h := four s
  have g := EightArms.threeCycle s
  have e : 2 ∣ 4^s := dvd_pow (by decide : 2 ∣ 4) p.ne'
  refine ⟨by omega,?_,by rw [h,pow_mul];rfl⟩
  split_ifs at g <;> omega

theorem start {L b A s : ℕ} (_l : 0<L) (p : 0<A) (q : 12*L<2^A)
    (u : A%2=0) (h : ok b s) :
    x A s%2=1 ∧ 3*x A s+1=2^a A s*v s ∧ L*(3*v s+1)<x A s := by
  unfold ok at h
  obtain ⟨o,r,_⟩ := tagData (s:=s) (by omega)
  have z : 2^A%3=1 := by
    rw [show A=2*(A/2) by omega,pow_mul,Nat.pow_mod]
    norm_num
  have f : (2^a A s*v s)%3=1 := by
    rw [Nat.mul_mod,r]
    unfold a
    split
    · rw [z];omega
    rw [pow_succ,Nat.mul_mod (2^A),z];norm_num;omega
  have m : A≤a A s := by unfold a;split <;>omega
  have even : 2 ∣ 2^a A s*v s :=
    dvd_mul_of_dvd_left (dvd_pow (dvd_refl _) (by omega)) _
  have w : 3*x A s+1=2^a A s*v s := by unfold x;omega
  have y := Nat.pow_le_pow_right (by decide : 0<2) m
  have j : 2 ∣ 2^A := dvd_pow (dvd_refl _) (by omega)
  have g : 12*L+2≤2^a A s := by omega
  refine ⟨by omega,w,?_⟩
  nlinarith [Nat.mul_le_mul_right (v s) g,show 1≤v s by omega]

theorem chain {x a v : ℕ} (o : x%2=1) (e : 3*x+1=2^a*v) {i : ℕ} (p : 0 < i) (q : i≤a) :
    run x i=2^(a-i)*v := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  have z : run x 1=2^n*(2^(a-(n+1))*v) := by
    rw [←mul_assoc,←pow_add]
    have g : a=n+(a-(n+1))+1 := by omega
    conv at e => rhs;lhs;rw [g,pow_succ]
    rw [run,run,T]
    split
    · omega
    rw [e];ring_nf;omega
  change run x (n+1)=_
  rw [Nat.add_comm n 1,shifted,z]
  exact (IslandPortDigitExclusion.half _ _).1

theorem mark {x a v L r : ℕ} (l : 0<L) (p : 0<a) (q : a<r)
    (o : x%2=1) (e : 3*x+1=2^a*v) (f : L*(3*v+1)<x) (b : v%2=1) :
    Tag L r x a ∧ run x a=v := by
  have g := chain o e p le_rfl
  rw [Nat.sub_self,pow_zero,one_mul] at g
  refine ⟨⟨q,?_,by rwa [g],by rwa [g]⟩,g⟩
  intro i h u
  by_cases z : i=0
  · rw [z,run]
    exact le_trans (by omega : x≤3*x+1) (Nat.le_mul_of_pos_left _ l)
  rw [chain o e (by omega) h.le] at u
  have d : 2 ∣ 2^(a-i)*v := dvd_mul_of_dvd_left (dvd_pow (dvd_refl _) (by omega)) _
  omega

theorem oddEq {s t a b : ℕ} (p : 0<s) (q : 0<t)
    (h : 2^a*v s=2^b*v t) : s=t := by
  have w := (tagData p).1
  have z := (tagData q).1
  rw [show v s=2*(v s/2)+1 by omega,show v t=2*(v t/2)+1 by omega] at h
  have e := (GuardRunPack.oddUnique h).2
  have r : (4:ℕ)^s=4^t := by rw [←four,←four];omega
  exact Nat.pow_right_injective (by decide : 1<(4:ℕ)) r

theorem casesPath {L r y m s u : ℕ} (q : Tag L r y m)
    (e : 3*y+1=2^m*v s) (w : y%2=1) (g : u∈path L r y) :
    u=y ∨ ∃ i : ℕ, u=2^i*v s := by
  obtain ⟨i,p,rfl⟩ := mem_image.mp g
  have h : i≤m := le_of_not_gt (fun h => q.2.2.2.not_ge ((mem_filter.mp p).2 m h q.2.2.1))
  by_cases b : i=0
  · exact .inl (by rw [b,run])
  exact .inr ⟨_,chain w e (by omega) h⟩

theorem apart {A L b s t : ℕ} (l : 0<L) (p : 0<A) (q : 12*L<2^A)
    (u : A%2=0) (h : ok b s) (g : ok b t) (d : s≠t) (hyp : 6*b<A ∨ (s≠1 ∧ t≠1)) :
    Disjoint (path L (A+2) (x A s)) (path L (A+2) (x A t)) := by
  have lower (i : ℕ) (m : ok b i) (j : ℕ) (n : ok b j) (k : ℕ) (good : 6*b<A ∨ i≠1) :
      x A i≠2^k*v j := by
    obtain ⟨w,e,_⟩ := start l p q u m
    unfold ok at m n
    have z := (tagData (s:=j) (by omega)).2.2
    have y := (tagData (s:=i) (by omega)).1
    have b1 := Nat.le_mul_of_pos_right (2^a A i) (show 0<v i by omega)
    intro f
    by_cases c : k=0
    · rw [c,pow_zero,one_mul] at f
      rcases good with gt|ne
      · have r := Nat.pow_lt_pow_right (by decide : 1<2) (show 2*j<a A i by unfold a;split <;> omega)
        omega
      apply ne
      apply oddEq (a:=a A i) (b:=2*j) (by omega) (by decide)
      rw [←e,f,z,show v 1=1 by decide,mul_one]
    have dv : 2 ∣ 2^k*v j := dvd_mul_of_dvd_left (dvd_pow (dvd_refl _) c) _
    omega
  have aux (i : ℕ) (m : ok b i) :
      Tag L (A+2) (x A i) (a A i) := by
    obtain ⟨w,e,f⟩ := start l p q u m
    unfold ok at m
    exact (mark l (by unfold a;split <;> omega) (by unfold a;split <;> omega)
      w e f (tagData (by omega)).1).1
  have b1 : 0<s := by unfold ok at h;omega
  have b2 : 0<t := by unfold ok at g;omega
  obtain ⟨o,e,_⟩ := start l p q u h
  obtain ⟨r,f,_⟩ := start l p q u g
  apply disjoint_left.mpr
  intro y a1 a2
  rcases casesPath (aux s h) e o a1 with v1|⟨k,v1⟩ <;>
    rcases casesPath (aux t g) f r a2 with v2|⟨j,v2⟩
  · exact d (oddEq b1 b2 (e.symm.trans (by rw [←v1,v2,f])))
  · exact lower _ h _ g j (by omega) (v1.symm.trans v2)
  · exact lower _ g _ h k (by omega) (v2.symm.trans v1)
  exact d (oddEq b1 b2 (v1.symm.trans v2))

def num (i : Idx) := 3*i.1+i.2+1
theorem attained (L b : ℕ) (l : 0<L) (_pos : 0<b) :
    ∃ (I : Finset Idx) (r : ℕ) (f t e : Idx → ℕ), I.card=2*b ∧
      (∀ i∈I, Tag L r (f i) (t i)) ∧
      (∀ i∈I, ∀ j∈I, i≠j → Disjoint (path L r (f i)) (path L r (f j))) ∧
      (∀ i∈I, ∃ k<t i, run (f i) k%2=1) ∧
      (∀ i∈I, e i<6*b ∧ 3*run (f i) (t i)+1=2^(e i)*1) := by
  let A := 2*(6*b+12*L+1)
  have p : 0<A := by unfold A;omega
  have q : 12*L<2^A := lt_trans (by unfold A;omega : 12*L<A) Nat.lt_two_pow_self
  have u : A%2=0 := by unfold A;omega
  let I := range b ×ˢ range 2
  have h (i : Idx) (m : i∈I) : ok b (num i) := by
    simp only [I,mem_product,mem_range] at m
    unfold ok num;omega
  have g (i : Idx) (m : i∈I) :
      Tag L (A+2) (x A (num i)) (a A (num i)) ∧
      run (x A (num i)) (a A (num i))=v (num i) := by
    obtain ⟨o,e,f⟩ := start l p q u (h i m)
    exact mark l (by unfold a;split <;> omega) (by unfold a;split <;> omega)
      o e f (tagData (by unfold num;omega)).1
  refine ⟨I,A+2,fun i => x A (num i),fun i => a A (num i),fun i => 2*num i,
    by simp [I,mul_comm],fun i m => (g i m).1,?_,?_,?_⟩
  · intro i m j n z
    refine apart l p q u (h i m) (h j n) ?_ (.inl (by unfold A;omega))
    simp only [I,mem_product,mem_range] at m n
    unfold num
    intro y
    exact z (Prod.ext (by omega) (by omega))
  · intro i m
    exact ⟨0,by dsimp only;unfold a;split <;> omega,(start l p q u (h i m)).1⟩
  intro i m
  have y := h i m
  unfold ok at y
  dsimp only
  refine ⟨by omega,?_⟩
  rw [(g i m).2,mul_one]
  exact (tagData (by unfold num;omega)).2.2
theorem fixedTime (L : ℕ) (l : 0<L) : ∃ r : ℕ, ∀ b : ℕ, 0<b →
    ∃ (I : Finset Idx) (f t e : Idx → ℕ), I.card=2*b-1 ∧
      (∀ i∈I, 1<run (f i) (t i)) ∧
      (∀ i∈I, Tag L r (f i) (t i)) ∧
      (∀ i∈I, ∀ j∈I, i≠j → Disjoint (path L r (f i)) (path L r (f j))) ∧
      (∀ i∈I, ∃ k<t i, run (f i) k%2=1) ∧
      (∀ i∈I, e i<6*b ∧ 3*run (f i) (t i)+1=2^(e i)*1) := by
  let A := 2*(12*L+1)
  refine ⟨A+2,?_⟩
  intro b bpos
  have p : 0<A := by unfold A;omega
  have q : 12*L<2^A := lt_trans (by unfold A;omega : 12*L<A) Nat.lt_two_pow_self
  have u : A%2=0 := by unfold A;omega
  let I := (range b ×ˢ range 2).erase (0,0)
  have big (i : Idx) (m : i∈I) : 1<num i := by
    by_contra! w
    apply (mem_erase.mp m).1
    unfold num at w
    exact Prod.ext (by omega) (by omega)
  have h (i : Idx) (m : i∈I) : ok b (num i) := by
    simp only [I,mem_erase,mem_product,mem_range] at m
    unfold ok num;omega
  have g (i : Idx) (m : i∈I) :
      Tag L (A+2) (x A (num i)) (a A (num i)) ∧
      run (x A (num i)) (a A (num i))=v (num i) := by
    obtain ⟨o,e,f⟩ := start l p q u (h i m)
    exact mark l (by unfold a;split <;> omega) (by unfold a;split <;> omega)
      o e f (tagData (by unfold num;omega)).1
  refine ⟨I,fun i => x A (num i),fun i => a A (num i),fun i => 2*num i,
    by unfold I;rw [card_erase_of_mem (by simp [bpos]),card_product,card_range,card_range,mul_comm],?_,fun i m => (g i m).1,?_,?_,?_⟩
  · intro i m
    dsimp only
    rw [(g i m).2]
    have w := four (num i)
    have y:=Nat.pow_lt_pow_right (by decide : 1<(4:ℕ)) (big i m)
    norm_num at y
    omega
  · intro i m j n z
    refine apart l p q u (h i m) (h j n) ?_ (.inr ⟨(big i m).ne',(big j n).ne'⟩)
    simp only [I,mem_erase,mem_product,mem_range] at m n
    unfold num
    intro y
    exact z (Prod.ext (by omega) (by omega))
  · intro i m
    exact ⟨0,by dsimp only;unfold a;split <;> omega,(start l p q u (h i m)).1⟩
  intro i m
  have y := h i m
  unfold ok at y
  dsimp only
  refine ⟨by omega,?_⟩
  rw [(g i m).2,mul_one]
  exact (tagData (by unfold num;omega)).2.2
end UniformOddSharp
#print axioms UniformOddSharp.four
#print axioms UniformOddSharp.tagData
#print axioms UniformOddSharp.start
#print axioms UniformOddSharp.chain
#print axioms UniformOddSharp.mark
#print axioms UniformOddSharp.oddEq
#print axioms UniformOddSharp.casesPath
#print axioms UniformOddSharp.apart
#print axioms UniformOddSharp.attained
#print axioms UniformOddSharp.fixedTime
