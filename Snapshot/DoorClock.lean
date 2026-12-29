-- Lean 4.19 / 4.30-rc2. BasinDoor. Times are for a specified source b.
import BasinDoor
namespace DoorClock
open CrossScale Clock24 GateTest FloorRoot GuardRepeat LastOdd StableEntry BasinDoor

def Period (z t : Nat) := 0<t ∧ run z t=z ∧ ∀ k, 0<k → run z k=z → t≤k

theorem inject {z t i j : Nat} (p : Period z t) (l : i<j) (h : j<t) :
    run z i≠run z j := by
  intro e
  have v : run z (i+(t-j))=z := by rw [shifted,e,← shifted,Nat.add_sub_of_le (by omega),p.2.1]
  have := p.2.2 _ (by omega) v
  omega

def deadline (n m t : Nat) := min (max n m) (n+(t-m))

theorem sharp {c b z t n m : Nat} (p : Period z t) (s : Hits z c)
    (f : BasinDoor.First c b n) (l : m<t) (e : run b n=run z m) (D : Nat) :
    (∃ i≤D, ∃ j≤D, run b i=run z j) ↔ deadline n m t≤D := by
  unfold deadline
  constructor
  · rintro ⟨i,v,j,w,r⟩
    have h : n≤i := Nat.le_of_not_gt fun a => f.2 i a (CycleArms.trans s ⟨j,r.symm⟩)
    by_cases g : n+(t-m)≤D
    · omega
    by_cases u : m≤D
    · omega
    have k : run z j=run z (m+(i-n)) := by
      rw [shifted z m,← e,← shifted,Nat.add_sub_of_le h,r]
    exact False.elim (inject p (by omega) (by omega) k)
  · intro a
    by_cases g : max n m≤D
    · exact ⟨n,by omega,m,by omega,e⟩
    exact ⟨n+(t-m),by omega,0,by omega,by rw [shifted,e,← shifted,Nat.add_sub_of_le (by omega),p.2.1,run]⟩

theorem failure {c b z t n : Nat} (p : Period z t) (s : Hits z c)
    (back : Hits c z) (f : BasinDoor.First c b n) (gap : b<z) (u : b%3≠0) :
    ∃ m<t, run b n=run z m ∧ ¬GuardSwitch.Check z (deadline n m t) ∧
    ∀ D, (∃ i≤D, ∃ j≤D, run b i=run z j) ↔ deadline n m t≤D := by
  obtain ⟨i,e⟩ := CycleArms.trans back f.1
  obtain ⟨m,l,k⟩ := GuardRepeat.reduce (i:=0) p.1 (show run z 0=run z t from p.2.1.symm) i
  have v := (k.trans e).symm
  have a := sharp p s f l v
  obtain ⟨r,h,j,w,g⟩ := (a _).mpr (Nat.le_refl _)
  exact ⟨m,l,v,fun q => q b gap u r h j w g,a⟩

theorem height {b W n s u : Nat} (q : At W b n s u) :
    2^(n-s)*(2^s*W+1)≤3^(n-s)*(b+1) := by
  have h := RiseExact.ceiling b (n-s)
  rwa [(LastOdd.path q).2 s (Nat.le_refl _)] at h
#print axioms sharp
#print axioms failure
#print axioms height
end DoorClock
