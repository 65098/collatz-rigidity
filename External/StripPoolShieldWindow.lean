-- Lean 4.30.0-rc2. Adapt IslandPortRatioFineWindow: later occurrence protects the whole earlier lot.
import StripPoolShieldHistory
namespace StripPoolShieldWindow
open StripPoolShieldHistory StripPoolShield IslandPortRatioFineWindow
open StripPoolWindow
open GuardDualTable GuardLinkFan GuardDualSlope ForestGateFamily Finset Classical GateTest Filter
open StripPoolFork StripPoolSample StripPoolAfter StripPoolPolicy StripPoolOnline
open IslandPortRatioPoolWord IslandPortRatioPoolMatch ForestPoolPairs IslandPortRatioPalette
open IslandPortRatioOrdered StripPoolDense StripPoolFrequent StripPoolBlind
noncomputable section
variable {n : ℕ}
def Block (f : ℕ → Sample n) (V : Finset ℕ) (i m : ℕ) :=
  ∃ E⊆V,E.card=m+1 ∧ i∈E ∧ ∃ Y : Finset ℕ,IslandPortRatioFine.floor n m<Y.card ∧
    ∀ y∈Y,(∀ j∈E,y∈bank f V j) ∧ ∃ W⊆V,E⊆W ∧ later n≤W.card ∧ Hidden f y W
def Output (r : Rule n) :=
  ∃ (f : ℕ → Sample n) (V : Finset ℕ), History (count n) f ∧
    Chose r f (count n) ∧ V⊆range (count n) ∧ 2^(46*height n/1000)<V.card ∧
    (∀ i∈V,∀ k∈V,key (F f i)=key (F f k)) ∧ ∃ i∈V,∀ m≤32, Block f V i m

theorem result (h : Ready n) {r : Rule n} (p : allowed r) : Output r := by
  obtain ⟨f,o,u,_⟩ := StripPoolShieldHistory.build h p le_rfl
  have d (i) (u : i<count n) : real (F f i) := peerReal (o.1 i u).1.1
  obtain ⟨V,s,b,c⟩ := StripPoolDense.extract h.1 d
  obtain ⟨D,t,l,g,w,q,j⟩ := IslandPortRatioFine.rates h.1 b
  have e (i) (v : i∈V) := supply h.1 (d i (mem_range.mp (s v)))
  obtain ⟨i,v,k⟩ := StripPoolRepeat.block V (range (2^bits n)) (fun i => words (F f i))
    (IslandPortRatioFine.size n) D (later n) t (fun i u => ⟨(e i u).1,l.trans (e i u).2⟩)
    (by rw [card_range];exact g) w ((Nat.two_pow_pos _).trans b)
    (Nat.two_pow_pos _) (by omega)
  refine ⟨f,V,o,u,s,b,c,i,v,?_⟩
  intro m m0
  obtain ⟨E,a,e0,b0,Y,l0,k0⟩ := k m (by omega)
  rw [j] at l0
  exact ⟨E,a,e0,b0,Y,IslandPortRatioFine.gain h.1 m0 l0,
    fun y t => ⟨k0 y t,retain h.1 (base o) s c a ⟨i,b0⟩ (k0 y t)⟩⟩


theorem prior {f : ℕ → Sample n} {V : Finset ℕ} {i w j r : ℕ}
    (a : 2^128≤n) (o : History (count n) f) (s : V⊆range (count n))
    (c : ∀ i∈V,∀ k∈V,key (F f i)=key (F f k)) (u : i∈V) (v : w∈bank f V i)
    (t : r∈rows (F f i)) (e : word (atRow (F f i) r)=w) (d : j ≤ i)
    (l : Fin (n+1)) (b : Bool) : ∀ z∈lot (f j),Shield n z (out (atRow (F f i) r) l b) := by
  have h := (mem_filter.mp v).2
  obtain ⟨k,K⟩ := card_pos.mp ((show 0<later n from Nat.two_pow_pos _).trans_le h)
  obtain ⟨m,g,q⟩ := mem_filter.mp K
  obtain ⟨r',r1,r2⟩ := mem_image.mp q
  have y := mem_range.mp (s m)
  have p := peerReal (o.1 k y).1.1
  have eq := same a (peerReal (o.1 i (mem_range.mp (s u))).1.1) p (c i u k m) t r1 (e.trans r2.symm) l
  have eq' : out (atRow (F f i) r) l b=out (atRow (F f k) r') l b := by
    cases b;exact eq.1;exact eq.2
  rw [eq']
  intro z Z
  exact o.2 k y j (d.trans_lt g) z Z _ (IslandPortRatioLot.allRows a (o.1 k y).1
    (v:=pivot (f k).1) (x:=r') p.2.2 (mem_erase.mp r1).2 l b)
#print axioms result
#print axioms prior
end
end StripPoolShieldWindow
