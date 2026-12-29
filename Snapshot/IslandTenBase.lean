-- Lean 4.19 / 4.30-rc2
import IslandTenLift
import IslandArms
namespace IslandTenBase
open OrbitBirth IslandRules CrossScale Clock24 GateTest WordCover IslandTenLift

def good (r : Nat) : Bool :=
  (List.range 11).all fun i => (List.range 11).all fun j =>
    let a := slope (2*r) i
    let b := slope (2*r+2) j
    let p := run (2*r) i+a
    let q := run (2*r+2) j+b
    decide ((a≤b ∧ p<q) ∨ (b≤a ∧ q<p))

theorem apartOf {y : Nat} (l : 512≤y) (g : good (y%512)=true) : Apart y := by
  intro i j a b
  let r := y%512
  let t := y/512-1
  have u := List.all_eq_true.mp g i (List.mem_range.mpr (by omega))
  have v := List.all_eq_true.mp u j (List.mem_range.mpr (by omega))
  change decide ((slope (2*r) i ≤ slope (2*r+2) j ∧
    run (2*r) i+slope (2*r) i < run (2*r+2) j+slope (2*r+2) j) ∨
    (slope (2*r+2) j ≤ slope (2*r) i ∧
    run (2*r+2) j+slope (2*r+2) j < run (2*r) i+slope (2*r) i))=true at v
  simp only [decide_eq_true_eq] at v
  rw [show 2*y+2=2*r+2+1024*(t+1) by unfold t r;omega,
      show 2*y=2*r+1024*(t+1) by unfold t r;omega,line _ _ _ a,line _ _ _ b,
      Nat.mul_succ,Nat.mul_succ (slope _ _)]
  rcases v with h|h <;> have := Nat.mul_le_mul_right t h.1 <;> omega

def short := [29,45,49,65,99,109,125,145,157,173,177,189,209,237,285,291,301,305,355,365,368,401,413,429,433,445,493]
def free (r : Nat) := r%4≠2 ∧ r%8≠4 ∧ r%32≠5 ∧ r∉short
instance (r : Nat) : Decidable (free r) := by unfold free;infer_instance
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem allGood : ((List.range 512).all fun r => !(decide (free r)) || good r)=true := by
  decide +kernel

def Open (y : Nat) := Island y ∧ free (y%512)
theorem sound {y : Nat} (h : Open y) (l : 512≤y) : Clean y ∧ Apart y := by
  have p := List.all_eq_true.mp allGood (y%512) (List.mem_range.mpr (by omega))
  have f := h.2
  change (!decide (free (y%512)) || good (y%512))=true at p
  simp only [f,decide_true,Bool.not_true,Bool.false_or] at p
  obtain ⟨_,a,b,_⟩ := f
  exact ⟨⟨h.1,by omega,by omega⟩,apartOf l p⟩
def pool : List (Nat × Nat × Nat) := [(1024, 512, 368), (1024, 512, 429), (1024, 512, 493), (1024, 1536, 173), (1024, 1536, 365), (1024, 1536, 557), (1024, 1536, 1133), (1024, 1536, 1325), (1536, 512, 368), (2048, 512, 368), (2048, 1536, 173), (2048, 1536, 557), (2048, 1536, 1325), (3072, 512, 368), (3072, 512, 429), (3072, 512, 493), (4096, 512, 29), (4096, 512, 125), (4096, 512, 157), (4096, 512, 189), (4096, 512, 285), (4096, 512, 368), (4096, 512, 413), (4096, 512, 429), (4096, 512, 445), (4096, 512, 493), (4096, 1536, 173), (4096, 1536, 557), (4096, 1536, 1325), (4608, 512, 99), (4608, 512, 237), (4608, 512, 355), (6144, 512, 29), (6144, 512, 125), (6144, 512, 157), (6144, 512, 189), (6144, 512, 285), (6144, 512, 368), (6144, 512, 413), (6144, 512, 429), (6144, 512, 445), (6144, 512, 493), (8192, 512, 99), (8192, 512, 237), (8192, 512, 291), (8192, 512, 355), (8192, 1536, 45), (8192, 1536, 173), (8192, 1536, 365), (8192, 1536, 557), (8192, 1536, 621), (8192, 1536, 813), (8192, 1536, 1133), (8192, 1536, 1197), (8192, 1536, 1325), (8192, 1536, 1389), (9216, 512, 237), (9216, 512, 429), (9216, 1536, 557), (9216, 1536, 1325), (12288, 512, 29), (12288, 512, 157), (12288, 512, 237), (12288, 512, 285), (12288, 512, 291), (12288, 512, 368), (12288, 512, 413), (12288, 1536, 45), (12288, 1536, 621), (12288, 1536, 813), (12288, 1536, 1197), (12288, 1536, 1389), (16384, 512, 99), (16384, 512, 237), (16384, 512, 355), (16384, 512, 368), (16384, 1536, 109), (16384, 1536, 173), (16384, 1536, 301), (16384, 1536, 557), (16384, 1536, 685), (16384, 1536, 877), (16384, 1536, 1069), (16384, 1536, 1325), (18432, 512, 237), (18432, 512, 429), (18432, 512, 493), (24576, 512, 29), (24576, 512, 99), (24576, 512, 157), (24576, 512, 237), (24576, 512, 285), (24576, 512, 291), (24576, 512, 355), (24576, 512, 368), (24576, 512, 413), (24576, 1536, 45), (24576, 1536, 365), (24576, 1536, 621), (24576, 1536, 813), (24576, 1536, 1133), (24576, 1536, 1197), (24576, 1536, 1389), (27648, 512, 99), (27648, 512, 355), (41472, 512, 368), (49152, 512, 99), (49152, 512, 291), (49152, 512, 355), (49152, 512, 368), (49152, 1536, 45), (49152, 1536, 621), (49152, 1536, 813), (49152, 1536, 1197), (49152, 1536, 1389), (55296, 512, 237), (65536, 512, 368), (65536, 1536, 45), (65536, 1536, 109), (65536, 1536, 301), (65536, 1536, 685), (65536, 1536, 813), (65536, 1536, 877), (65536, 1536, 1069), (65536, 1536, 1197), (82944, 512, 368), (98304, 1536, 621), (98304, 1536, 1389)]

def Map (y x : Nat) := ∃ u∈pool, x=u.2.1*(y/u.1)+u.2.2
def Route (x : Nat) := ∃ y, Open y ∧ Map y x ∧ x<3*(y+1) ∧ y<192*(x+1)

theorem rule (x k m i a b : Nat) (no : ¬Route (m*k+i))
    (ok : (a,m,i)∈pool ∧ b<a ∧ a%512=0 ∧ (b%4=2 ∨ free (b%512)) ∧
      m≤3*a ∧ i<3*(b+1) ∧ a≤192*m ∧ b<192*(i+1)) :
    ink x k (2*a) (2*b+1)=ink x k a b ∨ ink x k (2*a) (2*b+1)=ink x k a (b+1) := by
  unfold ink
  rw [Nat.mul_assoc,← Nat.add_assoc (2*(a*k)),← Nat.mul_add,← Nat.add_assoc (a*k)]
  by_cases p : Converges (2*(a*k+b)+1) ↔ Converges (a*k+b)
  · exact .inl ((same _ _ _).mpr p)
  right
  apply (same _ _ _).mpr
  apply Classical.byContradiction
  intro q
  have e : Converges (a*k+b) ↔ Converges (a*k+b+1) := by
    by_cases z : Converges (2*(a*k+b)+1) <;> simp [z] at p q <;> simp [p,q]
  obtain ⟨v,l,g,f,h1,h2,h3,h4⟩ := ok
  have d : 512∣a*k := Nat.dvd_mul_right_of_dvd (Nat.dvd_of_mod_eq_zero g) _
  have r : (a*k+b)%512=b%512 := by omega
  have f : free (b%512) := by
    have u := IslandArms.exclude (x:=a*k+b) ⟨e,fun j => p j.symm⟩
    exact f.resolve_left (by omega)
  have t : (a*k+b)/a=k := by
    rw [Nat.add_comm,Nat.add_mul_div_left _ _ (by omega : 0<a),Nat.div_eq_of_lt l,Nat.zero_add]
  have s := Nat.mul_le_mul_right k h1
  have w := Nat.mul_le_mul_right k h3
  rw [Nat.mul_assoc] at s w
  exact no ⟨_,⟨⟨e,fun j => p j.symm⟩,by rwa [r]⟩,⟨(a,m,i),v,by simp only [t]⟩,by omega,by omega⟩
theorem seed (k m b : Nat) (h : Island (m*k+b)) :
    let x := m*k+b
    ink x k m b=0 ∧ ink x k m (b+1)=0 ∧ ink x k (2*m) (2*b+1)=1 := by
  unfold ink
  dsimp only
  rw [← Nat.add_assoc,show (2*m)*k+(2*b+1)=2*(m*k+b)+1 by rw [Nat.mul_assoc,Nat.mul_add,Nat.add_assoc]]
  simp [col,h.1.symm,show ¬(Converges (2*(m*k+b)+1) ↔ Converges (m*k+b))
    from fun e => h.2 e.symm]

end IslandTenBase
