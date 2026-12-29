-- Lean 4.19 / 4.30.0-rc2. Pure kernel evaluations on explicitly listed witnesses.
import SummitPairTree
namespace SummitSeed
open SummitPairTree SummitTree SummitMultiplicity SummitRuns SummitDistinct GuardSummit
open PrimitiveRoots FloorUnion OddCharge WordCover Classical CrossScale Clock24

def Good (m i : Nat) := run i m=run (9*i+1) m ∧ run (9*i+1) m=run (81*i+10) m ∧
  odds i m=2+odds (9*i+1) m ∧ odds (9*i+1) m=2+odds (81*i+10) m
instance (m i : Nat) : Decidable (Good m i) := by unfold Good;infer_instance

theorem sound {m i : Nat} (h : Good m i) : pair m i := by
  rw [same]
  have a : val ⟨0,0⟩ i=i := by simp [val]
  have b : val ⟨1,2⟩ i=9*i+1 := by simp [val,Nat.add_comm]
  have c : val ⟨10,4⟩ i=81*i+10 := by unfold val;dsimp;omega
  unfold three miss
  rw [a,b,c]
  obtain ⟨e,f,g,k⟩ := h
  exact ⟨fun u => u ⟨e,by dsimp;omega⟩,fun u => u ⟨f,by dsimp;omega⟩⟩

theorem insert {m i j r : Nat} (h : Good m i) (l : i<j)
    (p : r≤tally (pair m) i) : r+1≤tally (pair m) j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have e : tally (pair m) (j+1)=tally (pair m) j+bit (pair m j) := rfl
    rw [e]
    by_cases u : i=j
    · subst i;simp [bit,sound h];exact p
    · have := ih (by omega);omega

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

theorem first : pair 11 1243 := sound (by decide +kernel)

theorem fourteen (k : Nat) :
    Edge (1285+4096*k) 14 ∧ Edge (1285+4096*k+2) 14 := by
  let n := 1285+4096*k
  have a : 3^n%2^14=3315 := by
    unfold n
    induction k with
    | zero => decide +kernel
    | succ k ih =>
      rw [Nat.mul_succ,← Nat.add_assoc,Nat.pow_add,Nat.mul_mod,ih,
        show 3^4096%2^14=1 by decide +kernel]
  have r : RiseClock.Row 2 14 3315 ∧ RiseClock.Row 4 14 3315 := by decide +kernel
  have u : run (peak n) 14=run (peak (n+2)) 14 := by
    unfold peak
    rw [Nat.pow_add 3 n 2,Nat.mul_comm (3^n) (3^2)]
    exact (RiseClock.extend r.1 a).symm
  have v : run (peak n) 14=run (peak (n+4)) 14 := by
    unfold peak
    rw [Nat.pow_add 3 n 4,Nat.mul_comm (3^n) (3^4)]
    exact (RiseClock.extend r.2 a).symm
  exact ⟨u,u.symm.trans v⟩

theorem seed : 127 ≤ tally (pair 16) (2^16) := by
  apply insert (i:=64731) (by decide +kernel) (by decide)
  apply insert (i:=63451) (by decide +kernel) (by decide)
  apply insert (i:=63195) (by decide +kernel) (by decide)
  apply insert (i:=62683) (by decide +kernel) (by decide)
  apply insert (i:=62395) (by decide +kernel) (by decide)
  apply insert (i:=62363) (by decide +kernel) (by decide)
  apply insert (i:=61495) (by decide +kernel) (by decide)
  apply insert (i:=61403) (by decide +kernel) (by decide)
  apply insert (i:=60635) (by decide +kernel) (by decide)
  apply insert (i:=60215) (by decide +kernel) (by decide)
  apply insert (i:=59099) (by decide +kernel) (by decide)
  apply insert (i:=58726) (by decide +kernel) (by decide)
  apply insert (i:=58587) (by decide +kernel) (by decide)
  apply insert (i:=58167) (by decide +kernel) (by decide)
  apply insert (i:=58075) (by decide +kernel) (by decide)
  apply insert (i:=57819) (by decide +kernel) (by decide)
  apply insert (i:=56539) (by decide +kernel) (by decide)
  apply insert (i:=56283) (by decide +kernel) (by decide)
  apply insert (i:=55259) (by decide +kernel) (by decide)
  apply insert (i:=55003) (by decide +kernel) (by decide)
  apply insert (i:=54491) (by decide +kernel) (by decide)
  apply insert (i:=54171) (by decide +kernel) (by decide)
  apply insert (i:=53047) (by decide +kernel) (by decide)
  apply insert (i:=52535) (by decide +kernel) (by decide)
  apply insert (i:=52443) (by decide +kernel) (by decide)
  apply insert (i:=52155) (by decide +kernel) (by decide)
  apply insert (i:=52023) (by decide +kernel) (by decide)
  apply insert (i:=51931) (by decide +kernel) (by decide)
  apply insert (i:=50907) (by decide +kernel) (by decide)
  apply insert (i:=50395) (by decide +kernel) (by decide)
  apply insert (i:=50107) (by decide +kernel) (by decide)
  apply insert (i:=49883) (by decide +kernel) (by decide)
  apply insert (i:=49115) (by decide +kernel) (by decide)
  apply insert (i:=48347) (by decide +kernel) (by decide)
  apply insert (i:=47835) (by decide +kernel) (by decide)
  apply insert (i:=47067) (by decide +kernel) (by decide)
  apply insert (i:=46811) (by decide +kernel) (by decide)
  apply insert (i:=46299) (by decide +kernel) (by decide)
  apply insert (i:=45879) (by decide +kernel) (by decide)
  apply insert (i:=45019) (by decide +kernel) (by decide)
  apply insert (i:=44251) (by decide +kernel) (by decide)
  apply insert (i:=43831) (by decide +kernel) (by decide)
  apply insert (i:=42715) (by decide +kernel) (by decide)
  apply insert (i:=42203) (by decide +kernel) (by decide)
  apply insert (i:=41783) (by decide +kernel) (by decide)
  apply insert (i:=41691) (by decide +kernel) (by decide)
  apply insert (i:=41147) (by decide +kernel) (by decide)
  apply insert (i:=40923) (by decide +kernel) (by decide)
  apply insert (i:=40379) (by decide +kernel) (by decide)
  apply insert (i:=40155) (by decide +kernel) (by decide)
  apply insert (i:=38875) (by decide +kernel) (by decide)
  apply insert (i:=38619) (by decide +kernel) (by decide)
  apply insert (i:=38399) (by decide +kernel) (by decide)
  apply insert (i:=38107) (by decide +kernel) (by decide)
  apply insert (i:=37819) (by decide +kernel) (by decide)
  apply insert (i:=37687) (by decide +kernel) (by decide)
  apply insert (i:=36059) (by decide +kernel) (by decide)
  apply insert (i:=35639) (by decide +kernel) (by decide)
  apply insert (i:=35547) (by decide +kernel) (by decide)
  apply insert (i:=35255) (by decide +kernel) (by decide)
  apply insert (i:=34523) (by decide +kernel) (by decide)
  apply insert (i:=34011) (by decide +kernel) (by decide)
  apply insert (i:=33723) (by decide +kernel) (by decide)
  apply insert (i:=33499) (by decide +kernel) (by decide)
  apply insert (i:=32955) (by decide +kernel) (by decide)
  apply insert (i:=31963) (by decide +kernel) (by decide)
  apply insert (i:=31707) (by decide +kernel) (by decide)
  apply insert (i:=30683) (by decide +kernel) (by decide)
  apply insert (i:=30427) (by decide +kernel) (by decide)
  apply insert (i:=30207) (by decide +kernel) (by decide)
  apply insert (i:=29915) (by decide +kernel) (by decide)
  apply insert (i:=29627) (by decide +kernel) (by decide)
  apply insert (i:=28902) (by decide +kernel) (by decide)
  apply insert (i:=28635) (by decide +kernel) (by decide)
  apply insert (i:=28471) (by decide +kernel) (by decide)
  apply insert (i:=27867) (by decide +kernel) (by decide)
  apply insert (i:=27447) (by decide +kernel) (by decide)
  apply insert (i:=26331) (by decide +kernel) (by decide)
  apply insert (i:=25958) (by decide +kernel) (by decide)
  apply insert (i:=25819) (by decide +kernel) (by decide)
  apply insert (i:=25399) (by decide +kernel) (by decide)
  apply insert (i:=25307) (by decide +kernel) (by decide)
  apply insert (i:=23771) (by decide +kernel) (by decide)
  apply insert (i:=23515) (by decide +kernel) (by decide)
  apply insert (i:=23259) (by decide +kernel) (by decide)
  apply insert (i:=22491) (by decide +kernel) (by decide)
  apply insert (i:=22235) (by decide +kernel) (by decide)
  apply insert (i:=21723) (by decide +kernel) (by decide)
  apply insert (i:=21403) (by decide +kernel) (by decide)
  apply insert (i:=20891) (by decide +kernel) (by decide)
  apply insert (i:=20279) (by decide +kernel) (by decide)
  apply insert (i:=19675) (by decide +kernel) (by decide)
  apply insert (i:=19255) (by decide +kernel) (by decide)
  apply insert (i:=19163) (by decide +kernel) (by decide)
  apply insert (i:=18139) (by decide +kernel) (by decide)
  apply insert (i:=17627) (by decide +kernel) (by decide)
  apply insert (i:=17339) (by decide +kernel) (by decide)
  apply insert (i:=17115) (by decide +kernel) (by decide)
  apply insert (i:=16347) (by decide +kernel) (by decide)
  apply insert (i:=15579) (by decide +kernel) (by decide)
  apply insert (i:=15067) (by decide +kernel) (by decide)
  apply insert (i:=14878) (by decide +kernel) (by decide)
  apply insert (i:=14299) (by decide +kernel) (by decide)
  apply insert (i:=14043) (by decide +kernel) (by decide)
  apply insert (i:=13531) (by decide +kernel) (by decide)
  apply insert (i:=13111) (by decide +kernel) (by decide)
  apply insert (i:=12251) (by decide +kernel) (by decide)
  apply insert (i:=11483) (by decide +kernel) (by decide)
  apply insert (i:=11063) (by decide +kernel) (by decide)
  apply insert (i:=9947) (by decide +kernel) (by decide)
  apply insert (i:=9435) (by decide +kernel) (by decide)
  apply insert (i:=9015) (by decide +kernel) (by decide)
  apply insert (i:=8923) (by decide +kernel) (by decide)
  apply insert (i:=7387) (by decide +kernel) (by decide)
  apply insert (i:=6107) (by decide +kernel) (by decide)
  apply insert (i:=5851) (by decide +kernel) (by decide)
  apply insert (i:=5631) (by decide +kernel) (by decide)
  apply insert (i:=5339) (by decide +kernel) (by decide)
  apply insert (i:=3291) (by decide +kernel) (by decide)
  apply insert (i:=2871) (by decide +kernel) (by decide)
  apply insert (i:=2779) (by decide +kernel) (by decide)
  apply insert (i:=1755) (by decide +kernel) (by decide)
  apply insert (i:=1382) (by decide +kernel) (by decide)
  apply insert (i:=1243) (by decide +kernel) (by decide)
  apply insert (i:=955) (by decide +kernel) (by decide)
  apply insert (i:=731) (by decide +kernel) (by decide)
  apply insert (i:=187) (by decide +kernel) (by decide)
  exact Nat.zero_le _

theorem many (s k : Nat) (o : s%2=1) (hi : 2*(16+k+3)≤s) (A : Nat → Nat)
    (g : ∀ i<2^(16+k)+2, Family (A i) (Index s i)) :
    2^k*127 ≤ tally (fun i => Drop (A i) (Index s i) (16+k+3)) (2^(16+k)+2) :=
  Nat.le_trans (Nat.mul_le_mul_left _ seed) (Nat.le_trans (SummitPairTree.mono _ _)
    (SummitMultiplicity.double _ _ o hi _ g))
#print axioms first
#print axioms fourteen
#print axioms seed
#print axioms many
end SummitSeed
