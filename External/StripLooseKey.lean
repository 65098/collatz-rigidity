-- Lean 4.30.0-rc2. Select a separate witness per master row, not one table per bucket.
import StripLooseLive
namespace StripLooseKey
open GuardLinkScale GuardLinkLive GuardLinkBook GuardDualTable GuardDualSlope
open ForestGateFamily StripTriNetwork ForestLateTable IslandPortDigitAfter GuardPackShape
open StripLoose Finset Classical
noncomputable section
variable {n m : ℕ} {S U : Finset ℕ} {F G : ℕ → Data n}

abbrev Token (n : ℕ) :=
  GuardDualSync.Code n × GuardDualStrip.Key n × (Bool × Col n × Col n) × Fin (stride n)
def amount (n : ℕ) := clock ((n+2)^6)*(5*(n+1)) + GuardDualStrip.extraFee n +
  (1+2*(n+1)) + (width n+5)
theorem sizeBound (n : ℕ) : Fintype.card (Token n)≤2^amount n := by
  let c := clock ((n+2)^6)
  have q : M n≤2^c := by
    have z : 7*(n+2)^6<2^c := Nat.lt_log2_self
    unfold M;omega
  have b : Fintype.card (GuardDualSync.Code n)≤2^(c*(5*(n+1))) := by
    rw [GuardDualSync.size,GuardDualSync.cost,pow_mul 2 c]
    exact Nat.pow_le_pow_left q _
  have z : 2*((n+1)*(n+1))≤2^(1+2*(n+1)) := by
    rw [pow_add,two_mul (n+1),pow_add]
    have h : n+1≤2^(n+1) := Nat.lt_two_pow_self.le
    exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul h h)
  rw [show Fintype.card (Token n) = Fintype.card (GuardDualSync.Code n) *
      (Fintype.card (GuardDualStrip.Key n) * (2*((n+1)*(n+1))*stride n)) by
    simp only [Token,Col,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]]
  have v := GuardDualStrip.price n
  unfold amount
  rw [pow_add (2:ℕ) (_+_) (width n+5),pow_add (2:ℕ) (_+_) (1+_),pow_add (2:ℕ) (_*_) _,
    mul_assoc _ _ (2^(width n+5)),mul_assoc (2^(_*_)) (2^(GuardDualStrip.extraFee n))]
  exact Nat.mul_le_mul b (Nat.mul_le_mul v (Nat.mul_le_mul_right (stride n) z))

theorem fits (a : 2^128≤n) : amount n≤height n/200 := by
  have c : clock ((n+2)^6) ≤ 6*(n+2)+3 := by
    apply (Nat.log2_lt (by positivity : 7*(n+2)^6≠0)).mpr
    rw [pow_add,pow_mul']
    have z := Nat.pow_le_pow_left (Nat.lt_two_pow_self : n+2<2^(n+2)).le 6
    have := Nat.pow_pos (show 0<n+2 by omega) (n:=6)
    omega
  have l : 1000000≤n := by omega
  rw [Nat.le_div_iff_mul_le (by decide : 0<200),height,Nat.le_div_iff_mul_le (by decide : 0<10)]
  have z := Nat.pow_le_pow_left (show n+1≤n+2 by omega) 6
  have d : (2*(n+2)^6+10+ (9*(6*(n+2)+3)+5)*(n+1))*2000≤(n+1)^6*4001 := by
    clear a c z
    obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le l
    ring_nf;omega
  unfold amount GuardDualStrip.extraFee width base
  linarith only [d,Nat.sub_add_cancel z,Nat.mul_le_mul_right (n+1) c,
    Nat.zero_le ((6*(n+2)+3)*(n+1)),Nat.zero_le n]

def token (Y : Data n) (A : Anchor n) : Token n :=
  (GuardDualSync.key Y,GuardDualStrip.record Y,(A.side,A.r,A.s),
    ⟨out Y A.s A.side%stride n,Nat.mod_lt _ (Nat.two_pow_pos _)⟩)
theorem modGap {a b t : ℕ} (l : a<b) (e : a%t=b%t) : a+t≤b := by
  have p := Nat.mod_add_div a t
  have q := Nat.mod_add_div b t
  have u : a/t<b/t := by
    by_contra! h
    have := Nat.mul_le_mul_left t h; omega
  have := Nat.mul_le_mul_left t u
  rw [Nat.mul_succ] at this
  omega

theorem group (a : 2^128≤n) (f : Loose S F) (sub : U⊆S)
    (A : ℕ → Anchor n) (d : ∀ i∈U, Ok (G i)) (link : ∀ i∈U,
      out (F i) (A i).r (A i).side=out (G i) (A i).s (A i).side)
    (same : ∀ i∈U,∀ k∈U,token (G i) (A i)=token (G k) (A k)) : Loose U G := by
  have base : Base U G :=
    ⟨⟨d,fun i u k v => GuardDualSync.decode (d i u) (d k v) (congrArg Prod.fst (same i u k v))⟩,
      fun i u k v => GuardDualStrip.decode (d i u) (d k v)
        (congrArg (fun x : Token n => x.2.1) (same i u k v))⟩
  rcases U.eq_empty_or_nonempty with h|⟨r,t⟩
  · exact loose a base 0 false (fun i u => by simp [h] at u)
  have eq (i) (u : i∈U) : A i=A r := by
    have y := congrArg (fun x : Token n => x.2.2.1) (same i u r t)
    change ((A i).side,(A i).r,(A i).s)=((A r).side,(A r).r,(A r).s) at y
    exact congrArg (fun z : Bool × Col n × Col n => Anchor.mk z.2.1 z.2.2 z.1) y
  apply loose a base (A r).s (A r).side
  intro i u k v ne
  have p := link i u
  have q := link k v
  have y := congrArg (fun x : Token n => x.2.2.2.val) (same i u k v)
  change out (G i) (A i).s (A i).side%stride n=out (G k) (A k).s (A k).side%stride n at y
  rw [eq i u] at p y
  rw [eq k v] at q y
  rcases lt_trichotomy (GuardDualStrip.low (F i)) (GuardDualStrip.low (F k)) with l|l|l
  · left; apply modGap _ y;rw [← p,← q];exact (StripLooseBand.mono f (sub u) (sub v) _ _).mp l
  · exact (ne (f.2.1 (sub u) (sub v) l)).elim
  right; apply modGap _ y.symm;rw [← p,← q];exact (StripLooseBand.mono f (sub v) (sub u) _ _).mp l

#print axioms sizeBound
#print axioms fits
#print axioms group
end
end StripLooseKey
