-- Lean 4.30.0-rc2. The next gate labels the entire prefix up to the extended clock.
import IslandPortGateLists
namespace IslandPortGateDest
open ForestGateFamily ForestGateUniversal IslandPortGateNormal IslandPortGateLists
open GateTest FloorVisits CrossScale Clock24 Finset Classical
noncomputable section
def dest (n x : ℕ) := if p : ∃ t, run x t≤2^lower n then run x (Nat.find p) else 0
theorem land {n x : ℕ} (a : Converges x) :
    ∃ t, Landing (2^lower n) x (dest n x) t := by
  obtain ⟨u,h⟩ := a
  have p : ∃ t, run x t≤2^lower n := ⟨u,by rw [h];exact Nat.two_pow_pos _⟩
  rw [dest,dif_pos p]
  exact ⟨Nat.find p,rfl,Nat.find_spec p,fun i l => lt_of_not_ge (Nat.find_min p l)⟩
theorem value {n x z t : ℕ} (h : Landing (2^lower n) x z t) : dest n x=z := by
  have p : ∃ i, run x i≤2^lower n := ⟨t,h.1.trans_le h.2.1⟩
  have e : Nat.find p=t := le_antisymm (Nat.find_min' p (h.1.trans_le h.2.1))
    (le_of_not_gt fun u => (h.2.2 _ u).not_ge (Nat.find_spec p))
  rw [dest,dif_pos p,e,h.1]
def ready (n z : ℕ) := normal n z ∧ 2^height n<2*z ∧ Converges z
theorem same {n z i : ℕ} (a : 20≤n) (p : ready n z) (u : i≤extra n) :
    dest n (run z i)=dest n z := by
  obtain ⟨t,f⟩ := land (n:=n) p.2.2
  have r : i≤t := le_of_not_gt fun l => (tall a p.1 p.2.1 (l.le.trans u)).not_ge (f.1.trans_le f.2.1)
  exact value (label (r:=0) f r).1
theorem highSide {B x z m : ℕ} (h : Landing B x z m) (v : 0<m) : B<2*z := by
  cases m with
  | zero => omega
  | succ m =>
    have e := h.2.2 m (by omega)
    rw [← h.1,run,T];split <;> omega
theorem carry {n x z m i : ℕ} (a : 20≤n) (h : Landing (2^height n) x z m)
    (p : ready n z) (u : i≤m+extra n) : dest n (run x i)=dest n z := by
  obtain ⟨t,f⟩ := land (n:=n) p.2.2
  have g : Landing (2^lower n) x (dest n z) (m+t) := by
    refine ⟨by rw [shifted,h.1,f.1],f.2.1,fun j l => ?_⟩
    by_cases b : j<m
    · exact (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)).trans_lt (h.2.2 _ b)
    have e := f.2.2 (j-m) (by omega)
    rwa [← h.1,← shifted,Nat.add_sub_of_le (by omega : m≤j)] at e
  have r : extra n<t := lt_of_not_ge fun l => (tall a p.1 p.2.1 l).not_ge (f.1.trans_le f.2.1)
  exact value (label (r:=0) g (by omega : i≤m+t)).1
def available (n : ℕ) (Z : Finset ℕ) :=
  ∃ T ⊆ ForestGatePacking.candidates n, T.card=n+1 ∧ ForestGatePacking.bundle n T ∧
    ∀ z∈T, ready n z ∧ dest n z∉Z

theorem obtainSet {n : ℕ} (a : 2^128≤n) {D : Book} (h : family D n)
    {Z : Finset ℕ} (hi : ∀ j, InBlock j n → D j (height n)=irregular n)
    (lo : ∀ j, InBlock j n → D j (lower n)=Z) : available n Z := by
  let F := ForestGatePacking.candidates n
  let R := F.filter fun z => ¬(ready n z ∧ dest n z∉Z)
  have f : Wide n R := by
    obtain ⟨y,T,b,s,v,g⟩ := h
    refine ⟨y,T,b,?_,v,g⟩
    intro j u
    obtain ⟨l,r,p,m,z,t,w,c,d⟩ := s j u
    have j0 : InBlock j n := ⟨l,r⟩
    obtain ⟨e,k,o,_⟩ := scale a j0
    refine ⟨l,r,ForestGateKept.sub _ _ p,m,z,t,w,c,?_⟩
    have conv := (mem_filter.mp (edgeSub _ _ p)).2.2.1
    have norm : normal n z := by
      rw [hi j j0] at d
      exact fun h => d (mem_filter.mpr ⟨mem_range.mpr (t.2.1.trans_lt
        (Nat.pow_lt_pow_right (by decide) (by omega))),h⟩)
    have q : ready n z := ⟨norm,highSide t w,by rw [← t.1];exact (WordCover.reach _ _).mp conv⟩
    obtain ⟨i,b0⟩ := land (n:=n) conv
    have x := ForestGateKept.avoid p e (k.le.trans o) b0
    rw [lo j j0] at x
    have eq := carry (by omega : 20≤n) t q (Nat.zero_le _)
    change dest n (prefixAt y j)=dest n z at eq
    rw [eq] at x
    exact fun h => (mem_filter.mp h).2 ⟨q,x⟩
  obtain ⟨T,s,c,d,b⟩ := ForestGatePacking.pick f
  exact ⟨T,s,c,b,fun z l => of_not_not fun h => disjoint_left.mp d l (mem_filter.mpr ⟨s l,h⟩)⟩
#print axioms obtainSet
#print axioms carry
end
end IslandPortGateDest
