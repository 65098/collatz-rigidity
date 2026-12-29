-- Lean 4.30.0-rc2. The master row disappears. The two witnesses can both depend on the anchor.
import StripLooseAll
namespace StripLoosePair
open GuardLinkScale GuardDualTable GuardDualSlope GuardDualFuture ForestGateFamily
open ForestLateScale StripLoose StripLooseKey Finset Classical
noncomputable section
variable {n : ℕ} {S : Finset ℕ} {F G : ℕ → Data n}
def Conflict (n x : ℕ) :=
  ∃ (X Y : Data n) (A : Anchor n) (j k : Col n) (t : ℕ),
    Ok X ∧ Ok Y ∧ out X A.r A.side=x ∧ out Y A.s A.side=x ∧
    t≤last n ∧ Offset A j k 14 X Y ∧ Near (2^cut n t) (2^t) (X.z j) (Y.v k)
def slot (j : Col n) (b : Bool) : Anchor n := ⟨j,j,b⟩
def keyAt (X : Data n) (j : Col n) (b : Bool) := token X (slot j b)
theorem group (a : 2^128≤n) (j : Col n) (b : Bool) (d : ∀ i∈S, Ok (F i))
    (link : ∀ i∈S, out (F i) j b=i)
    (same : ∀ i∈S,∀ k∈S,keyAt (F i) j b=keyAt (F k) j b) : Loose S F := by
  have base : Base S F :=
    ⟨⟨d,fun i u k v => GuardDualSync.decode (d i u) (d k v) (congrArg Prod.fst (same i u k v))⟩,
      fun i u k v => GuardDualStrip.decode (d i u) (d k v)
        (congrArg (fun x : Token n => x.2.1) (same i u k v))⟩
  apply loose a base j b
  intro i u k v ne
  have y := congrArg (fun x : Token n => x.2.2.2.val) (same i u k v)
  change out (F i) j b%stride n=out (F k) j b%stride n at y
  rw [link i u,link k v] at y ⊢
  exact ne.lt_or_gt.imp (fun h => modGap h y) (fun h => modGap h y.symm)

def charge (n : ℕ) := height n-cut n 0+7
theorem single (f : Loose S F) (g : Loose S G) {A : Anchor n} {j k : Col n} {t : ℕ}
    (l : t≤last n) (e : ∀ i∈S, out (F i) A.r A.side=out (G i) A.s A.side)
    (d : ∀ i∈S, Offset A j k 14 (F i) (G i))
    (h : ∀ i∈S, Near (2^cut n t) (2^t) ((F i).z j) ((G i).v k)) :
    S.card≤2^charge n := by
  rcases S.eq_empty_or_nonempty with q|⟨r,m⟩
  · simp [q]
  have mem (i) (v : i∈S) : (i,i)∈GuardLinkScale.join S S F G A :=
    mem_filter.mpr ⟨mem_product.mpr ⟨v,v⟩,e i v⟩
  have p : 2^height n ≤ 2^cut n t*(2^0*2^(height n-cut n t)) := by
    rw [pow_zero,one_mul,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have cap := StripLooseLive.count (j:=j) (l:=k) f g (mem r m) (d r m)
    (Nat.two_pow_pos _) p (2^t)
  refine le_trans ?_ (le_trans cap ?_)
  · apply card_le_card_of_injOn (fun i => (i,i))
    · intro i w;exact mem_filter.mpr ⟨mem i w,h i w⟩
    exact fun i _ k _ q => congrArg Prod.fst q
  have y : (2*2^t+1)*7≤2^(t+5) := by
    rw [pow_add];have := Nat.two_pow_pos t;omega
  have z : 3*2^(height n-cut n t)+1≤2^(height n-cut n t+2) := by
    rw [pow_add];have := Nat.two_pow_pos (height n-cut n t);omega
  apply (Nat.mul_le_mul y z).trans
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by unfold charge cut last at *;omega)

abbrev Index (n : ℕ) := (Bool × Col n × Col n) × (Col n × Col n) × Fin (last n+1) ×
  Token n × Token n
def idx (X Y : Data n) (A : Anchor n) (j k : Col n) (t : ℕ) (l : t≤last n) : Index n :=
  ((A.side,A.r,A.s),(j,k),⟨t,Nat.lt_succ_of_le l⟩,keyAt X A.r A.side,keyAt Y A.s A.side)
def fee (n : ℕ) := 1+4*(n+1)+6*(n+1)+amount n+amount n
theorem entries (n : ℕ) : Fintype.card (Index n)≤2^fee n := by
  have p : n+1≤2^(n+1) := Nat.lt_two_pow_self.le
  have k := Nat.mul_le_mul p p
  have f := Nat.mul_le_mul (Nat.mul_le_mul_left 2 k) (Nat.mul_le_mul k
    (Nat.mul_le_mul (ForestLateScale.length n) (Nat.mul_le_mul (sizeBound n) (sizeBound n))))
  rw [show Fintype.card (Index n) = (2*((n+1)*(n+1))) * (((n+1)*(n+1)) *
      ((last n+1)*(Fintype.card (Token n)*Fintype.card (Token n)))) by
    simp only [Index,Col,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]]
  apply f.trans
  simp only [← pow_add]
  rw [← pow_succ',← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by unfold fee;omega)
#print axioms single
#print axioms entries
end
end StripLoosePair
