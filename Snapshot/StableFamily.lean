-- Lean 4.19.0 / 4.30.0-rc2. StableEntry and EffectiveFamily.
import StableEntry
import EffectiveFamily
namespace StableFamily
open StableEntry StableBasin EffectiveScale ForwardFloors CrossScale Clock24 FloorRoot

theorem delayed {a d J B r m i v n : Nat} {f : Nat → Nat}
    (F : Family (fun x => Base a x ∧ Falling B r x) d J m f)
    (p : i<m) (q : v<m) (w : i≠v)
    (s : Floor a (run (2^d+f i) n)) : 3*d<n := by
  obtain ⟨j,e⟩ := (F.1 v q).2.1.1
  obtain ⟨t,g⟩ := s.1
  exact (disjoint F p q w (s:=n) (t:=j+t) (by rw [shifted (2^d+f v),e,g])).1

theorem dichotomy {a d J B r m i v : Nat} {f : Nat → Nat}
    (F : Family (fun x => Base a x ∧ Falling B r x) d J m f)
    (p : i<m) (q : v<m) (w : i≠v) (aa : a%3≠0) (lo : a<2^d)
    (g : Guard a (2^d+f i)) :
    let x := 2^d+f i
    ∃ n, 3*d<n+1 ∧ r≤n+1 ∧ First a x (n+1) ∧
      (∀ j≥n+1, Floor a (run x j)) ∧
      ((run x (n+1)=a ∧ run x n=2*a ∧ ∀ t, 0<t → run a t≠a) ∨
       (3*a+1≤2*run x (n+1) ∧ (run x (n+1)%9=2 ∨ run x (n+1)%9=8) ∧
        ∃ t, 0<t ∧ run a t=a)) := by
  obtain ⟨h,u⟩ := (F.1 i p).2
  obtain ⟨n,s,b⟩ := entry g aa h (by omega)
  refine ⟨n,delayed F p q w s.1,late g u s.1,s,stable g s.1,?_⟩
  rcases b with e|⟨e,c⟩
  · exact .inl e
  · exact .inr ⟨e,c,returns g h.1 s (by omega)⟩
#print axioms delayed
#print axioms dichotomy
end StableFamily
