-- Lean 4.19 / 4.30.0-rc2. StableEntry. Source-side first hit and canonical target time.
import StableEntry
namespace GuardedCount
open CrossScale Clock24 GateTest StableEntry FloorRoot PrimitiveRoots
open FloorUnion OddCharge WordCover Classical

def Join (a y s t : Nat) :=
  y%3≠0 ∧ run y s=run a t ∧
  (∀ i<s, ¬Hits (run y i) a) ∧ (∀ j<t, run a j≠run y s)

theorem unique {a y s t i j : Nat} (h : Join a y s t) (p : Join a y i j) :
    s=i ∧ t=j := by
  have l : i≤s := Nat.le_of_not_gt fun b => p.2.2.1 _ b ⟨t,h.2.1.symm⟩
  have r : s≤i := Nat.le_of_not_gt fun b => h.2.2.1 _ b ⟨j,p.2.1.symm⟩
  have e := Nat.le_antisymm r l
  subst i
  exact ⟨rfl,Nat.le_antisymm (Nat.le_of_not_gt fun b => h.2.2.2 j b p.2.1.symm)
    (Nat.le_of_not_gt fun b => p.2.2.2 t b h.2.1.symm)⟩

-- No need to assume the future is injective.
theorem onward {a y s t : Nat} (g : Guard a a) (p : Join a y s t) (i : Nat) :
    a≤run y i := by
  by_cases h : i≤s
  · exact g t _ (s-i) (GateTest.unit y i p.1)
      (by rw [← shifted,Nat.add_sub_of_le h,p.2.1])
  · exact g (t+(i-s)) _ 0 (GateTest.unit y i p.1)
      (by rw [run,shifted,← p.2.1,← shifted,Nat.add_sub_of_le (by omega)])

theorem band {a y s t : Nat} (g : Guard a a) (p : Join a y s t)
    (l : 3*y+1<4*a) :
    a≤y ∧ (y%36=7 ∨ y%36=19 ∨ y%36=23 ∨ y%36=31) := by
  have b : a≤y := onward g p 0
  have o : y%4=3 := by
    have v := onward g p 1
    have u := onward g p 2
    simp only [run,T] at v u
    split at v <;> split at u <;> split at u <;> omega
  have alt : y%3=2 → y%9=5 := by
    intro h
    by_cases e : y%9=5
    · exact e
    have v : run ((2*y-1)/3) 1=y := by simp only [run,T];split <;> omega
    have w := g t ((2*y-1)/3) (1+s) (by omega)
      (by rw [shifted,v,p.2.1])
    omega
  have u := p.1
  exact ⟨b,by omega⟩

def Table (a m : Nat) (Y S T : Nat → Nat) :=
  (∀ i<m, Join a (Y i) (S i) (T i)) ∧
  ∀ i<m, ∀ j<m, S i=S j → T i=T j → odds (Y i) (S i)=odds (Y j) (S j) → i=j

theorem injective {a m : Nat} {Y S T : Nat → Nat} (p : Table a m Y S T)
    {i j : Nat} (l : i<m) (r : j<m) (e : Y i=Y j) : i=j := by
  have v := p.1 i l
  rw [e] at v
  obtain ⟨b,c⟩ := unique v (p.1 j r)
  exact p.2 _ l _ r b c (by rw [e,b])

theorem flat (m : Nat) : tally (fun _ => True) m=m := by
  unfold tally
  induction m with
  | zero => rfl
  | succ m ih => rw [bill,ih];simp [bit]

def code (y : Nat) := if y%36=7 then 0 else if y%36=19 then 1 else if y%36=23 then 2 else 3

theorem count {a m B : Nat} {Y S T : Nat → Nat} (p : Table a m Y S T)
    (g : Guard a a) (range : 3*B+1<4*a) (lo : a≤B) :
    tally (fun i => Y i≤B) m ≤ 4*((B-a)/36+1) := by
  let tag := fun i => 4*((Y i-a)/36)+code (Y i)
  apply cover _ (fun v i => Y i≤B ∧ tag i=v)
  · intro i l u
    have h := (band g (p.1 i l) (by omega)).1
    refine ⟨tag i,?_,u,rfl⟩
    unfold tag code;repeat' first | omega | split
  · intro v r i l j b h f
    apply injective p l b
    obtain ⟨w,e⟩ := h
    obtain ⟨u,d⟩ := f
    have a1 := band g (p.1 i l) (by omega)
    have a2 := band g (p.1 j b) (by omega)
    unfold tag code at e d
    split at e <;> split at d <;> repeat' first | omega | split at e | split at d
#print axioms band
#print axioms count
end GuardedCount
