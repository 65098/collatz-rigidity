-- Lean 4.30.0-rc2. No restriction to the three designated columns or to designated rows.
import StripFuzzyRect
namespace StripFuzzyExtra
open GuardLinkScale GuardDualTable GuardDualFuture GuardDualSlope ForestGateFamily ForestLateScale
open GuardLinkRect CrossScale GateTest Finset Classical FloorVisits StripFuzzyBand StripFuzzySpan
open StripFuzzyClosed StripLooseFar
noncomputable section
variable {n : ℕ} {D E : ℕ → Data n} {S T : Finset ℕ} {X Y F : Data n}
def reach (n : ℕ) := radius n (last n)
theorem large (n : ℕ) : 2^(49*height n/100) ≤ reach n := by
  apply Nat.pow_le_pow_right (by decide)
  unfold cut last;omega

theorem away (w : Clear F) (u : Ok X) (v : Ok Y) {i : Col n} {A : Anchor n} {t : ℕ}
    (l : t≤last n) (e : Around (out F i A.side) (out X A.r A.side) (radius n t))
    (f : Around (out F i A.side) (out Y A.s A.side) (radius n t))
    {j k : Col n} (d : Offset A j k 14 X Y) : ¬Near (2^cut n t) (2^t) (X.z j) (Y.v k) :=
  fun h => w i A.side ⟨X,Y,A,j,k,⟨t,Nat.lt_succ_of_le l⟩,u,v,⟨e,f,d⟩,h⟩

theorem grow {x y t : ℕ} (l : t≤last n) (e : Around x y (reach n)) :
    Around x y (radius n t) := by
  have p : reach n≤radius n t := Nat.pow_le_pow_right (by decide) (by unfold cut;omega)
  unfold Around at *;omega

theorem protect (a : 2^128≤n) (w : Clear F) (u : Ok X) (v : Ok Y)
    {i : Col n} {A : Anchor n} (e : Around (out F i A.side) (out X A.r A.side) (reach n))
    (f : Around (out F i A.side) (out Y A.s A.side) (reach n)) {j k : Col n}
    (d : Offset A j k 14 X Y) : Protected n (X.z j) (Y.v k) := by
  have b := fun t l => away w u v l (grow l e) (grow l f) d (t:=t)
  have c := ((u.2 j).2.2.2.2.2.2).1
  have q := ((v.2 k).2.2.2.2.2.2).2
  obtain ⟨p,h,r⟩ := ForestLateFree.budget a
  refine ⟨c,q,b,fun _ x _ y => window a u v (b _ p) h r x y,?_⟩
  intro t l B x y m k t1 t2 xm yk m1 k1 bound
  refine ⟨by rw [← t1.1];exact (WordCover.reach _ _).mp c,
    by rw [← t2.1];exact fun z => q ((WordCover.reach _ _).mpr z),?_⟩
  rw [pow_succ']
  exact pass (b t l) t1 t2 xm yk m1 k1 bound

theorem data (g : Closed S D) {x} (u : x∈S) : Ok (D x) :=
  StripTriGraph.ok (ForestLateTable.source g.1.1.1.1.1.1.1 u)
theorem extra (a : 2^128≤n) (g : Closed S D) {x} (u : x∈S) (v : Ok Y)
    {A : Anchor n} {j k : Col n}
    (d : Offset A j k 14 (D x) Y)
    (f : Around (out (D x) A.r A.side) (out Y A.s A.side) (reach n)) :
    Protected n ((D x).z j) (Y.v k) :=
  protect (A:=A) (i:=A.r) a (g.1.2 x u) (data g u) v
    ⟨Nat.le_add_right _ _,Nat.le_add_right _ _⟩ f d

theorem gap (g : Closed S D) {x} (u : x∈S) (v : Ok Y)
    {A : Anchor n} {j k : Col n} {t} (l : t≤last n)
    (d : Offset A j k 14 (D x) Y)
    (p : Near (2^cut n t) (2^t) ((D x).z j) (Y.v k)) :
    let z := out (D x) A.r A.side
    let y := out Y A.s A.side
    z+radius n t<y ∨ y+radius n t<z := by
  have r : ¬Around (out (D x) A.r A.side) (out Y A.s A.side) (radius n t) :=
    fun w => away (A:=A) (i:=A.r) (g.1.2 x u) (data g u) v l
      ⟨Nat.le_add_right _ _,Nat.le_add_right _ _⟩ w d p
  unfold Around at r;dsimp;omega

theorem aligned (a : 2^128≤n) (g : Closed S D) (h : Closed T E)
    {x y} (u : x∈S) (v : y∈T) {r s j k : Col n} {b : Bool}
    (p : (D x).h r=(E y).h s)
    (f : Around (out (D x) r b) (out (E y) s b) (reach n))
    (l : (E y).h k+14≤(D x).h j) :
    Protected n ((D x).z j) ((E y).v k) :=
  extra (A:=⟨r,s,b⟩) a g u (data h v)
    (by change (D x).h r+(E y).h k+14≤(D x).h j+(E y).h s;omega) f
#print axioms large
#print axioms protect
#print axioms extra
#print axioms gap
#print axioms aligned
end
end StripFuzzyExtra
