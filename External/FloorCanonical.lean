import FloorMeet

/-! Least positive representative of the entire coalescence class, not
only of points seen on the forward orbit of the source. -/
namespace FloorCanonical
open Finset FloorMeet Q3ShellCount FloorClock CrossScale
variable {h x b : ℕ}

def path (D x : ℕ) := (range (D+1)).image (run x)
def candidates (h x : ℕ) :=
  (Icc 1 h).filter fun b => (path (limit h) x ∩ path (limit h) b).Nonempty

def label (h x : ℕ) :=
  if e : (candidates h x).Nonempty then (candidates h x).min' e else 0

theorem mem : b ∈ candidates h x ↔ 0<b ∧ b ≤ h ∧ byTime (limit h) x b := by
  rw [candidates,mem_filter,mem_Icc]
  constructor
  · rintro ⟨⟨p,u⟩,z,w⟩
    obtain ⟨l,r⟩ := mem_inter.mp w
    obtain ⟨i,a,e⟩ := mem_image.mp l
    obtain ⟨j,d,g⟩ := mem_image.mp r
    exact ⟨p,u,i,Nat.le_of_lt_succ (mem_range.mp a),
      j,Nat.le_of_lt_succ (mem_range.mp d),e.trans g.symm⟩
  rintro ⟨p,u,i,a,j,d,g⟩
  exact ⟨⟨p,u⟩,_,mem_inter.mpr ⟨mem_image.mpr ⟨i,mem_range.mpr
    (Nat.lt_succ_of_le a),g⟩,mem_image.mpr ⟨j,mem_range.mpr (Nat.lt_succ_of_le d),rfl⟩⟩⟩

theorem existsClass (p : 0<x) : ∃ b : ℕ, 0<b ∧ meet x b := ⟨x,p,0,0,rfl⟩

noncomputable def least (x : ℕ) : ℕ := by
  classical
  exact if p : 0<x then Nat.find (existsClass p) else 0

theorem spec (p : 0<x) :
    0<least x ∧ meet x (least x) ∧ ∀ b, 0<b → meet x b → least x ≤ b := by
  classical
  rw [least,dif_pos p]
  exact ⟨(Nat.find_spec (existsClass p)).1,(Nat.find_spec (existsClass p)).2,
    fun _ q e => Nat.find_min' (existsClass p) ⟨q,e⟩⟩

theorem exact (a : x ∈ box h) (e : x ∉ exceptional h) :
    label h x = least x := by
  classical
  obtain ⟨i,r,u⟩ := side a e
  have p := (Nat.two_pow_pos h).trans_le (mem_Ico.mp a).1
  obtain ⟨v,t,s⟩ := spec p
  have w := (s (run x i) (GateTest.pos _ _ p) ⟨i,0,rfl⟩).trans u
  have o : cap h ∈ choices h := max'_mem _ _
  obtain ⟨c,z⟩ := mem_filter.mp o
  obtain ⟨m,d,n,j,g⟩ := z _ u _ w (tails t i 0)
  have f : early h + reserve h = limit h := by unfold early reserve limit; omega
  have y : least x ∈ candidates h x := mem.mpr
    ⟨v,w.trans (Nat.le_of_lt_succ (mem_range.mp c)),i+m,by omega,n,by omega,
      by rw [Clock24.shifted x i]; exact g⟩
  have b : (candidates h x).Nonempty := ⟨_,y⟩
  rw [label,dif_pos b]
  apply le_antisymm (min'_le _ _ y)
  obtain ⟨q,_,i,_,j,_,l⟩ := mem.mp (min'_mem _ b)
  exact s _ q ⟨i,j,l⟩

theorem trans {x y z : ℕ} (a : meet x y) (d : meet y z) : meet x z := by
  obtain ⟨i,j,f⟩ := a
  obtain ⟨k,l,g⟩ := d
  exact ⟨i+k,l+j,by rw [Clock24.shifted x i,Clock24.shifted z l,f,←g,
    ←Clock24.shifted,←Clock24.shifted,Nat.add_comm j k]⟩

theorem symm {x y : ℕ} (a : meet x y) : meet y x := by
  obtain ⟨i,j,e⟩ := a
  exact ⟨j,i,e.symm⟩

theorem eq_iff {x y : ℕ} (a : 0<x) (b : 0<y) :
    least x = least y ↔ meet x y := by
  obtain ⟨u,p,f⟩ := spec a
  obtain ⟨v,q,g⟩ := spec b
  constructor
  · intro e
    rw [e] at p
    exact trans p (symm q)
  intro e
  exact le_antisymm (f _ v (trans e q)) (g _ u (trans (symm e) p))

theorem classify {x y : ℕ} (a : x ∈ box h) (p : x ∉ exceptional h)
    (b : y ∈ box h) (q : y ∉ exceptional h) :
    label h x = label h y ↔ meet x y := by
  rw [exact a p,exact b q]
  exact eq_iff ((Nat.two_pow_pos _).trans_le (mem_Ico.mp a).1)
    ((Nat.two_pow_pos _).trans_le (mem_Ico.mp b).1)

#print axioms exact
#print axioms classify
end FloorCanonical
