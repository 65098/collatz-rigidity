-- Lean 4.30.0-rc2. A single same-key family with both popular terminal words and persistent shared words.
import StripPoolThreshold
namespace StripPoolPriority
open ForestGateFamily GuardLinkFan Finset Classical GateTest Filter
open StripPoolSample StripPoolPolicy StripPoolBlind StripPoolOnline StripPoolWindow StripPoolRank
open IslandPortRatioPoolWord IslandPortRatioPalette IslandPortRatioOrdered ForestPoolPairs
open StripPoolTerminal StripPoolThreshold StripPoolFork
noncomputable section
variable {n i j y s : ℕ} {f : ℕ → Sample n} {V : Finset ℕ}
theorem extract (a : 2^128≤n) {f : ℕ → Pair n}
    (p : ∀ i<count n,real (f i)) :
    ∃ W⊆range (count n),2^(46*height n/1000+1)<W.card ∧
      ∀ i∈W,∀ j∈W,key (f i)=key (f j) := by
  let V := range (count n)
  let T := fun c => V.filter fun i => key (f i)=c
  have m : (colors n).card*2^(46*height n/1000+1)<V.card := by
    unfold V count
    rw [card_range]
    apply lt_of_le_of_lt (Nat.mul_le_mul_right _ (size a))
    rw [←pow_add]
    have h : 10000≤height n := by
      have u := Nat.le_self_pow (by decide : 6≠0) (n+1)
      unfold height;omega
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  have c : V⊆(colors n).biUnion T := fun i h =>
    mem_biUnion.mpr ⟨_,member a (p i (mem_range.mp h)),mem_filter.mpr ⟨h,rfl⟩⟩
  have e : ∃ c∈colors n,2^(46*height n/1000+1)<(T c).card := by
    by_contra! e
    apply m.not_ge
    apply (card_le_card c).trans
    apply card_biUnion_le.trans
    rw [← smul_eq_mul,← sum_const]
    exact sum_le_sum e
  obtain ⟨c0,_,b⟩ := e
  exact ⟨T c0,filter_subset ..,b,fun i u j r =>
    (mem_filter.mp u).2.trans (mem_filter.mp r).2.symm⟩



theorem mass (a : 2^128≤n) (o : Ordered (count n) (fun _ => True) f)
    (c : Chose (popular n) f (count n)) (s : V⊆range (count n))
    (k : ∀ i∈V,∀ j∈V,key (F f i)=key (F f j))
    (p : 2^(46*height n/1000+1)<V.card) :
    2^(46*height n/1000)<(V.filter (good f)).card := by
  obtain ⟨h,b⟩ := StripPoolRates.room a
  let L := 2^(97*height n/100-1)
  let T := V.filter fun i => ¬good f i
  have q : L+num n≤N n-1 := by
    have t : num n+1≤L := by
      have e : num n<L := Nat.pow_lt_pow_right (by decide : 1<2) (by omega)
      exact e
    have z : N n=L*2 := by
      unfold L N;rw [←pow_succ];congr 1;omega
    omega
  have g : T.card*L≤2^bits n*demand n := by
    apply le_trans _ (scarce a o s k)
    rw [←smul_eq_mul,←sum_const]
    apply le_trans _ (sum_le_sum_of_subset (show T⊆V from filter_subset ..))
    apply sum_le_sum
    intro i v
    obtain ⟨u,r⟩ := mem_filter.mp v
    have := low a o c (mem_range.mp (s u)) r
    omega
  have r : 2^bits n*demand n≤2^(46*height n/1000)*L := by
    unfold demand L;rw [←pow_add,←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have t := Nat.le_of_mul_le_mul_right (g.trans r) (show 0<L from Nat.two_pow_pos _)
  have w := card_filter_add_card_filter_not (s:=V) (p:=good f)
  rw [pow_succ] at p;unfold T at t;omega

def Joint (n : ℕ) :=
  ∃ (f : ℕ → Sample n) (V : Finset ℕ), Ordered (count n) (fun _ => True) f ∧
    Chose (popular n) f (count n) ∧ V⊆range (count n) ∧ 2^(46*height n/1000)<V.card ∧
    (∀ i∈V,∀ k∈V,key (F f i)=key (F f k)) ∧
    (∀ i∈V,good f i) ∧ (V.biUnion (finalWords f)).card=V.card*num n ∧
    ∃ i∈V,∀ m≤32, Block f V i m

theorem result (h : Ready n) : Joint n := by
  obtain ⟨f,o,u,_⟩ := build h (legal h.1) le_rfl
  have d (i) (u : i<count n) : real (F f i) := peerReal (o.1 i u).1.1
  obtain ⟨A,l,p,g⟩ := extract h.1 d
  let V := A.filter (good f)
  have s : V⊆range (count n) := (filter_subset ..).trans l
  have c := fun i (x : i∈V) k (y : k∈V) => g i (mem_filter.mp x).1 k (mem_filter.mp y).1
  have b : 2^(46*height n/1000)<V.card := mass h.1 o u l g p
  obtain ⟨D,t,l,g,w,q,j⟩ := StripPoolRates.rates h.1 b
  have e (i) (v : i∈V) := supply h.1 (d i (mem_range.mp (s v)))
  obtain ⟨i,v,k⟩ := StripPoolRepeat.block V (range (2^bits n)) (fun i => words (F f i))
    (StripPoolRates.size n) D (StripPoolFrequent.later n) t (fun i u => ⟨(e i u).1,l.trans (e i u).2⟩)
    (by rw [card_range];exact g) w ((Nat.two_pow_pos _).trans b)
    (Nat.two_pow_pos _) (by omega)
  refine ⟨f,V,o,u,s,b,c,fun _ x => (mem_filter.mp x).2,price h.1 o u s c,i,v,?_⟩
  intro m m0
  obtain ⟨E,a,e0,b0,Y,l0,k0⟩ := k m (by omega)
  rw [j] at l0
  exact ⟨E,a,e0,b0,Y,StripPoolRates.gain h.1 m0 l0,
    fun y t => ⟨k0 y t,retain h.1 o s c a ⟨i,b0⟩ (k0 y t)⟩⟩


theorem forced (bad : ∃ x,0<x ∧ ¬Converges x) :
    ∃ᶠ n in atTop, 2^128≤n ∧ Joint n :=
  (StripPoolFork.forced bad).mono fun _ h => ⟨h.1,result h⟩
#print axioms mass
#print axioms result
#print axioms forced
end
end StripPoolPriority
