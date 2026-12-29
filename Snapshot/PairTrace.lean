-- Lean 4.19.0; requires OrbitCharge and LateTrace.
import OrbitCharge
namespace PairTrace
open Clock24 CrossScale FloorVisits SharedTrace OrbitCharge FloorRoot Classical

def First (x y t : Nat) :=
  Hits (run x t) y ∧ ∀ i<t, ¬Hits (run x i) y

def Limit (B H : Nat) := ∀ x≤B, ∀ y≤B, ∀ t, First x y t → run x t≤H

theorem bound (f : Nat → Nat → Prop)
    (h : ∀ i, ∃ b, ∀ v, f i v → v≤b) (B : Nat) :
    ∃ b, ∀ i≤B, ∀ v, f i v → v≤b := by
  induction B with
  | zero =>
    obtain ⟨b,q⟩ := h 0
    exact ⟨b,fun i l => by rw [show i=0 by omega];exact q⟩
  | succ B ih =>
    obtain ⟨b,q⟩ := ih
    obtain ⟨c,r⟩ := h (B+1)
    refine ⟨b+c,?_⟩
    intro i l v p
    by_cases e : i≤B
    · have := q i e v p;omega
    · rw [show i=B+1 by omega] at p
      have := r v p;omega

theorem finite (B : Nat) : ∃ H, Limit B H := by
  let P := fun x y v => ∃ t, First x y t ∧ run x t=v
  have single (x y : Nat) : ∃ b, ∀ v, P x y v → v≤b := by
    by_cases p : ∃ t, First x y t
    · obtain ⟨t,f⟩ := p
      refine ⟨run x t,?_⟩
      rintro v ⟨s,g,rfl⟩
      have a : s≤t := Nat.le_of_not_gt (fun h => g.2 t h f.1)
      have b : t≤s := Nat.le_of_not_gt (fun h => f.2 s h g.1)
      rw [show s=t by omega];omega
    · exact ⟨0,fun _ ⟨t,g,_⟩ => False.elim (p ⟨t,g⟩)⟩
  have a (x : Nat) : ∃ b, ∀ v, (∃ y≤B, P x y v) → v≤b := by
    obtain ⟨b,g⟩ := bound (P x) (single x) B
    exact ⟨b,fun v ⟨y,l,j⟩ => g y l v j⟩
  obtain ⟨H,g⟩ := bound (fun x v => ∃ y≤B, P x y v) a B
  exact ⟨H,fun x p y q t r => g x p _ ⟨y,q,t,r,rfl⟩⟩

theorem shadow {x y t z s B : Nat} (e : Hits (run x t) y)
    (p : Landing B x z s) (h : t≤s) : Ever B 1 (fun _ => y) x := by
  obtain ⟨i,g⟩ := e
  exact ⟨z,s,p,0,by decide,i+(s-t),by dsimp;rw [shifted,g,← shifted,Nat.add_sub_of_le h,p.1]⟩

-- Asymmetric first hit. No need to exclude cycles, nor to assume the
-- two occurrences minimize both times simultaneously.
theorem alternative {x y z v i j t B H : Nat} (p : Landing B x z i)
    (q : Landing B y v j) (b : Limit B H) (f : First x y t) (l : H<run x t) :
    Ever B 1 (fun _ => y) x ∨ Ever B 1 (fun _ => x) y := by
  by_cases r : t≤i
  · exact Or.inl (shadow f.1 p r)
  obtain ⟨u,g⟩ := f.1
  by_cases s : u≤j
  · exact Or.inr (shadow ⟨t,g.symm⟩ q s)
  have w : First z v (t-i) := by
    constructor
    · exact ⟨u-j,by rw [← p.1,← q.1,← shifted,← shifted,Nat.add_sub_of_le (by omega),
        Nat.add_sub_of_le (by omega),g]⟩
    · rintro a e ⟨c,k⟩
      exact f.2 (i+a) (by omega) ⟨j+c,by rw [shifted,shifted x,q.1,p.1,k]⟩
  have h := b z p.2.1 v q.2.1 _ w
  rw [← p.1,← shifted,Nat.add_sub_of_le (by omega)] at h
  omega
#print axioms finite
#print axioms alternative
end PairTrace
