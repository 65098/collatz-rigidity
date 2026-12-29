-- Lean 4.30.0-rc2. Adapt IslandPortRatioFineJoint.finish, retaining Shield on every pair.
import StripPoolShieldPack
namespace StripPoolShieldJoint
open StripPoolShield
open ForestGateFamily ForestPoolPairs ForestHiddenPrefix ForestHiddenBlock ForestJointSafe
open StripPoolSample StripPoolPolicy StripPoolBlind IslandPortRatioHiddenList
open GuardLinkPoolPhase IslandPortRatioPoolWord IslandPortRatioHiddenBox
open GuardDualSlope StripPoolAfter StripNearTest IslandPortRatioPalette IslandPortRatioOrdered
open IslandPortRatioFinePack StripPoolOnline StripPoolFrequent
open Finset Classical Filter GateTest
noncomputable section
variable {n : ℕ} {f : ℕ → Sample n} {E Y Z : Finset ℕ} {m : ℕ}
def Protected (f : ℕ → Sample n) (E T : Finset ℕ) (k : ℕ) :=
  ∀ x∈T,∀ y∈T,x≠y → ∀ i∈E,∀ v∈E,∀ s∈rows (F f i),∀ t∈rows (F f v),
    word (atRow (F f i) s)=x → word (atRow (F f v) t)=y →
    ∀ j b,(∀ l c,Shield n (out (atRow (F f i) s) j b) (out (atRow (F f v) t) l c)) ∧
      out (atRow (F f i) s) j b≤out (atRow (F f v) t) j b+2^(height n-k)
theorem finish (a : 2^128≤n) (l : m≤32) (p : ∀ i∈E, real (F f i))
    (c : ∀ i∈E,∀ j∈E,key (F f i)=key (F f j))
    (ord : Ordered (StripPoolPolicy.count n) (fun _ => True) f) (sub : E⊆range (StripPoolPolicy.count n))
    (ne : E.Nonempty) (s : ∀ y∈Y, Hidden f y E)
    (h : 2^large n m<Y.card) (z : Z.card≤2^budget n m) :
    ∃ W⊆Y,W.card=2^budget n m ∧ (∀ y∈W, Safe f E Z y) ∧
    ∀ k d R : ℕ,k≤height n → d+1≤cut n → (d+2)*E.card+R+k<budget n m →
      ∃ T⊆W,2^R<T.card ∧ Joint f E Z T d ∧ Protected f E T k ∧
        ∀ y∈T,∀ i∈E,∀ r∈rows (F f i),word (atRow (F f i) r)=y →
          ∀ j b,∀ z∈Z,z∈shell n → Shield n z (out (atRow (F f i) r) j b) := by
  obtain ⟨i,t⟩ := ne
  unfold Hidden at s
  choose! r u e using s
  let P := F f i
  let X := fun y => r y i
  have v : ∀ y∈Y,X y∈rows P ∧ word (atRow P (X y))=y :=
    fun y b => ⟨(u y b i t).1,(u y b i t).2.1⟩
  obtain ⟨W,w,g,b0,t0⟩ := StripPoolShieldPack.packing a l (p i t) X v h z
  have mem (y) (j : Fin (n+1)) (b : Bool) :
      out (atRow P (X y)) j b∈points P X y := mem_image.mpr ⟨(j,b),mem_univ _,rfl⟩
  have safe0 (y) (b : y∈W) : Safe f E Z y := by
    refine ⟨r y,⟨fun q d => ⟨(u y (w b) q d).1,(u y (w b) q d).2.1,
      (u y (w b) q d).2.2.1⟩,e y (w b)⟩,?_⟩
    intro q d j l0 x x0
    rcases x0 with ⟨x1,x2⟩|⟨o,m0,o0⟩
    · rw [e y (w b) q d i t]
      exact (b0 y b _ (mem y j l0) x x1 x2).1
    suffices H : ∀ q∈E,∀ o, o ≤ q → ∀ x∈lot (f o), Strong n x (out (atRow (F f q) (r y q)) j l0) from
      H q d o m0 x o0
    intro j1 q1 j2 q2 x3 x4
    rcases q2.eq_or_lt with rfl|o1
    · exact (u y (w b) j2 q1).2.2.2 j l0 x3 x4
    have z0 := mem_range.mp (sub q1)
    exact ord.2 j1 z0 j2 o1 x3 x4 _ (IslandPortRatioLot.allRows a (ord.1 j1 z0).1
      (v:=pivot (f j1).1) (x:=r y j1) (p j1 q1).2.2 (mem_erase.mp (u y (w b) j1 q1).1).2 j l0)
  refine ⟨W,w,g,safe0,?_⟩
  intro k d R k0 d0 h0
  obtain ⟨U,h1,v1,e1⟩ := group k0 (show 0<W.card by rw [g];exact Nat.two_pow_pos _)
  have m0 : 2^((d+2)*E.card)*2^R<U.card := by
    apply Nat.lt_of_mul_lt_mul_left (a:=2^k)
    rw [←pow_add,←pow_add]
    exact (Nat.pow_lt_pow_right (by decide) (by omega : k+((d+2)*E.card+R)<budget n m)).trans_le (g ▸ v1)
  obtain ⟨T,q,j0,r0⟩ := select a p c ⟨i,t⟩ (fun y b => safe0 y (h1 b)) d0 m0
  refine ⟨T,q.trans h1,j0,r0,?_⟩
  have eq (x) (b : x∈T) (j) (o : j∈E) (s) (d1 : s∈rows (F f j)) (d2 : word (atRow (F f j) s)=x)
      (h b1) : out (atRow (F f j) s) h b1=out (atRow P (X x)) h b1 := by
    have e2 := v x (w (h1 (q b)))
    have m1 := same a (p j o) (p i t) (c j o i t) d1 e2.1 (d2.trans e2.2.symm) h
    cases b1;exact m1.1;exact m1.2
  refine ⟨?_,?_⟩
  case refine_2 =>
    intro y Y k J x Xy o j b w0 g1 g2
    rw [eq y Y k J x Xy o]
    exact b0 y (h1 (q Y)) _ (mem y j b) w0 g1 g2
  intro x b y o f0 j r1 j' r2 x0 t1 y0 t2 m1 m2 h2 b2
  rw [eq x b j r1 x0 t1 m1]
  constructor
  · intro l0 c0
    rw [eq y o j' r2 y0 t2 m2]
    exact t0 x (h1 (q b)) y (h1 (q o)) f0 _ (mem x h2 b2) _ (mem y l0 c0)
  rw [eq y o j' r2 y0 t2 m2]
  have qx := v x (w (h1 (q b)))
  have qy := v y (w (h1 (q o)))
  exact side a (p i t) qx.1 qy.1 (k:=k) (by rw [qx.2,qy.2];exact e1 x (q b) y (q o)) h2 b2

theorem base {k} (h : Protected f E Y k) : IslandPortRatioFineJoint.Complex f E Y k := by
  intro x b y o f0 j r1 j' r2 x0 t1 y0 t2 m1 m2 h2 b2
  obtain ⟨p,q⟩ := h x b y o f0 j r1 j' r2 x0 t1 y0 t2 m1 m2 h2 b2
  exact ⟨fun l c => (p l c).1,q⟩
#print axioms finish
#print axioms base
end
end StripPoolShieldJoint
