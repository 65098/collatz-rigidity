import Proofs.ClockProgress

/-!
At fixed clocks d,h the quotient of the endpoint fixes the entire
dyadic block of the source. Scaling both periods by three additionally
retains whether the source is a unit modulo three.
-/
namespace ClockResidue
open CrossScale Clock24 ChargeLanding WordClasses WordCover OddCharge
open Classical

theorem blockBound (x d m : Nat) (p : x < 2^d*m) :
    run x d < 3^odds x d*m := by
  induction d generalizing x m with
  | zero => simpa [run,odds] using p
  | succ d ih =>
    rw [Nat.pow_succ,Nat.mul_right_comm] at p
    have e : T x < 2^d*(3^(x%2)*m) := by
      by_cases h : x%2=0
      · simp [T,h]; omega
      · rw [show x%2=1 by omega,Nat.pow_one,Nat.mul_left_comm]
        unfold T; split <;> omega
    have v := ih (T x) _ e
    rw [Nat.add_comm d 1,shifted,splitOdds]
    simp only [odds,run,Nat.zero_add,Nat.pow_add]
    rw [Nat.mul_comm (3^(x%2)),Nat.mul_assoc]
    exact v

theorem shiftBlock (r d m q : Nat) :
    odds (r+2^d*m*q) d = odds r d ∧
    run (r+2^d*m*q) d = run r d + 3^odds r d*m*q := by
  rw [Nat.mul_assoc,Nat.mul_assoc (3^_)]
  exact DeepFork.shadow r (m*q) d

theorem reduce (x d m : Nat) (p : 0<m) :
    odds (x%(2^d*m)) d=odds x d ∧
    run (x%(2^d*m)) d=run x d%(3^odds x d*m) ∧
    x/(2^d*m)=run x d/(3^odds x d*m) := by
  have a := Nat.mod_lt x (Nat.mul_pos (Nat.pow_pos (by decide : 0<2) (n:=d)) p)
  obtain ⟨u,v⟩ := shiftBlock (x%(2^d*m)) d m (x/(2^d*m))
  rw [Nat.mod_add_div] at u v
  have g := blockBound _ _ _ a
  rw [← u] at v g
  rw [v, Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt g,
    Nat.add_mul_div_left _ _ (Nat.mul_pos (Nat.pow_pos (by decide)) p),
    Nat.div_eq_of_lt g,Nat.zero_add]
  exact ⟨u.symm,rfl,rfl⟩

theorem localize {x d h z : Nat} (p : key d x=(z,h)) :
    x/2^d=z/3^h ∧ key d (x%2^d)=(z%3^h,h) := by
  have v := reduce x d 1 (by decide)
  have e : run x d=z := congrArg Prod.fst p
  have g : odds x d=h := congrArg Prod.snd p
  simp only [Nat.mul_one,e,g] at v
  exact ⟨v.2.2,Prod.ext v.2.1 v.1⟩

theorem visitorBlock {x z s h d y : Nat} (free : ClockProgress.Free x)
    (r : ClockProgress.Record x d z s h) (v : ClockProgress.Visitor x z s y) :
    y/2^d=z/3^h ∧ key d (y%2^d)=(z%3^h,h) :=
  localize ((ClockProgress.visitorKey free r).mp v)


def unitSource (d h z x : Nat) := x%3≠0 ∧ key d x=(z,h)

theorem unitBlock (d h z x : Nat) :
    unitSource d h z x ↔
      x/(2^d*3)=z/3^(h+1) ∧ unitSource d h (z%3^(h+1)) (x%(2^d*3)) := by
  have a := reduce x d 3 (by decide)
  have m : x%(2^d*3)%3=x%3 := by
    rw [Nat.mul_comm (2^d)]
    exact Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right _ _)
  unfold unitSource key
  simp only [Prod.mk.injEq, m,Nat.pow_succ 3,a.1,a.2.1]
  constructor
  · rintro ⟨p,e,o⟩
    subst z; subst h
    exact ⟨a.2.2,p,rfl,rfl⟩
  · rintro ⟨u,p,g,e⟩
    apply And.intro p
    refine ⟨?_,e⟩
    subst h
    have f := Nat.mod_add_div (run x d) (3^odds x d*3)
    rw [g,← a.2.2,u,Nat.mod_add_div] at f
    exact f.symm

def support (d h z : Nat) := ∃ x, unitSource d h z x

theorem supportIff (d h z : Nat) :
    support d h z ↔ ∃ r<2^d*3, unitSource d h (z%3^(h+1)) r := by
  constructor
  · rintro ⟨x,p⟩
    exact ⟨_,Nat.mod_lt _ (Nat.mul_pos (Nat.pow_pos (by decide)) (by decide)),
      ((unitBlock _ _ _ _).mp p).2⟩
  · rintro ⟨r,a,p⟩
    refine ⟨r+2^d*3*(z/3^(h+1)),(unitBlock _ _ _ _).mpr ?_⟩
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt a,
      Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt a,Nat.zero_add]
    exact ⟨rfl,p⟩

theorem periodic (d h z w : Nat) (e : z%3^(h+1)=w%3^(h+1)) :
    support d h z ↔ support d h w := by
  rw [supportIff,supportIff,e]

noncomputable def multiplicity (d h z : Nat) :=
  bill (fun r => bit (unitSource d h (z%3^(h+1)) r)) (2^d*3)

theorem finiteCount (d h z : Nat) :
    multiplicity d h z =
      bill (fun r => bit (unitSource d h z (r+2^d*3*(z/3^(h+1))))) (2^d*3) := by
  apply Competition.sumEq
  intro r a
  rw [unitBlock d h z,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt a,
      Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt a,Nat.zero_add]; simp


theorem supportBound (d h : Nat) :
    bill (fun z => bit (support d h z)) (3^(h+1)) ≤
    bill (fun r => bit (r%3≠0 ∧ odds r d=h)) (2^d*3) := by
  let f := fun z r => bit (unitSource d h z r)
  have a : bill (fun z => bit (support d h z)) (3^(h+1)) ≤
      bill (fun z => bill (f z) (2^d*3)) (3^(h+1)) := by
    apply HubVariance.mono
    intro z hz
    by_cases p : support d h z
    · obtain ⟨r,hr,g⟩ := (supportIff d h z).mp p
      rw [Nat.mod_eq_of_lt hz] at g
      have u (n : Nat) (t : r<n) : 1≤bill (f z) n := by
        induction n with
        | zero => omega
        | succ n ih =>
          rw [bill]
          by_cases e : r=n
          · subst n; simp [f,g,bit]
          · have := ih (by omega);omega
      simpa [bit,p] using u _ hr
    · simp [bit,p]
  rw [TripleAverage.swap f] at a
  apply Nat.le_trans a
  apply HubVariance.mono
  intro r _
  by_cases p : r%3≠0 ∧ odds r d=h
  · have e := CollatzResearch.exclusiveBill (fun z => unitSource d h z r) (3^(h+1))
      (fun i _ j _ g l => congrArg Prod.fst (g.2.symm.trans l.2))
    simpa [f,bit,p] using e
  · have v (z : Nat) : ¬unitSource d h z r := fun u => p ⟨u.1,congrArg Prod.snd u.2⟩
    simp [f,bit,v,Competition.empty]


/-- A binary prefix gives at most two fine ternary classes with unit sources. -/
theorem twoPerPrefix (d h : Nat) :
    bill (fun z => bit (support d h z)) (3^(h+1)) ≤
    2*bill (fun r => bit (odds r d=h)) (2^d) := by
  apply Nat.le_trans (supportBound d h)
  let f := fun r => bit (r%3≠0 ∧ odds r d=h)
  have g : 2^d%3=1 ∨ 2^d%3=2 := by
    induction d with
    | zero => decide
    | succ d ih => rw [Nat.pow_succ];omega
  have e : bill f (2^d*3) = FoldShell.sum f 0 (2^d+2^d+2^d) := by
    simp [FoldShell.sum,show 2^d*3=2^d+2^d+2^d by omega]
  rw [e,FoldShell.join,FoldShell.join]
  unfold FoldShell.sum
  rw [← TripleAverage.add,← TripleAverage.add,← TripleAverage.scale]
  apply HubVariance.mono
  intro i _
  have a := (DeepFork.shadow i 1 d).1
  have b := (DeepFork.shadow i 2 d).1
  rw [Nat.mul_one,Nat.add_comm i] at a
  rw [show i+2^d*2=2^d+2^d+i by omega] at b
  unfold f
  simp only [Nat.zero_add,a,b,bit]
  repeat' first | omega | split

end ClockResidue
