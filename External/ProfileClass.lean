import FloorLaw
import ProfileCharge

namespace ProfileClass
open CrossScale Q1Retention NetCharge NetSum Classical Filter Topology
noncomputable section
abbrev O := {y : ℕ // y%2=1}
def expand (p : O × ℕ) := 2^p.2 * p.1.val

theorem strip (y : O) (e : ℕ) : oddPart (2^e*y.val)=y.val := by
  induction e with
  | zero => simpa using od y.val y.property
  | succ e ih => rw [pow_succ',mul_assoc,ev,ih]

theorem injective : Function.Injective expand := by
  rintro ⟨a,i⟩ ⟨b,j⟩ h
  change 2^i*a.val=2^j*b.val at h
  have e : a=b := Subtype.ext ((strip a i).symm.trans
    ((congrArg oddPart h).trans (strip b j)))
  subst b
  have p := a.property
  have t := Nat.eq_of_mul_eq_mul_right (show 0<a.val by omega) h
  rw [show i=j from Nat.pow_right_injective (by decide : 1<2) t]

theorem covers {y : ℕ} (p : 0<y) : y ∈ Set.range expand := by
  obtain ⟨_,o,_⟩ := description y p
  obtain ⟨i,h⟩ := PeriodSources.power y
  exact ⟨(⟨_,o⟩,i),h.symm⟩

variable {P : ℕ → Prop}

theorem invariant (h : ∀ x, P (T x) ↔ P x) (y e : ℕ) : P (2^e*y) ↔ P y := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ',mul_assoc,←h (2*(2^e*y)),show T (2*(2^e*y))=2^e*y by simp [T]]
    exact ih

theorem raw (h : ∀ x, P (T x) ↔ P x) :
    HasSum (fun y : O => if P y.val then ∑' e : ℕ, charge (2^e*y.val) else 0) (net P) := by
  have t : Summable (fun p : O × ℕ => part P (expand p)) := (paid P).comp_injective injective
  have e : ∑' p : O × ℕ, part P (expand p) = net P := by
    apply injective.tsum_eq (f:=part P)
    intro x hx
    apply covers
    by_contra! n
    have : x=0 := by omega
    exact hx (by simp [this,part,NetCharge.zero])
  have q (y : O) : (∑' i : ℕ, part P (expand (y,i))) =
      if P y.val then ∑' i : ℕ, charge (2^i*y.val) else 0 := by
    by_cases p : P y.val <;> simp [part,expand,invariant h,p]
  rw [←e,t.tsum_prod]
  simp_rw [←q]
  exact t.prod.hasSum

open ProfileCharge

def κ := ScaleLog.D/2

theorem positive : 0<κ := half_pos ScaleLog.pos

theorem paid : Summable (fun y : O => beta y.val) := by
  have t := (raw (P:=fun _ => True) (fun _ => Iff.rfl)).summable
  simpa only [if_true,beta] using t

theorem absolute : Summable (fun y : O => |beta y.val|) := paid.abs

theorem budget : (∑' y : O, |beta y.val|) ≤ ∑' x : ℕ, |charge x| := by
  have q : Summable (fun p : O × ℕ => |charge (expand p)|) :=
    NetSum.absolute.comp_injective injective
  have g : (∑' p : O × ℕ, |charge (expand p)|) = ∑' x : ℕ, |charge x| := by
    apply injective.tsum_eq (f:=fun x => |charge x|)
    intro x hx
    apply covers
    by_contra! n
    have : x=0 := by omega
    exact hx (by simp [this,NetCharge.zero])
  rw [←g,q.tsum_prod]
  apply absolute.tsum_le_tsum _ q.prod
  intro y
  have p := y.property
  simpa only [Real.norm_eq_abs,beta,expand] using
    norm_tsum_le_tsum_norm (ProfileCharge.paid (y:=y.val) (by omega)).norm

theorem compress (h : ∀ x, P (T x) ↔ P x) :
    HasSum (fun y : O => if P y.val then beta y.val else 0) (net P) := raw h

theorem net_density (P : ℕ → Prop) : net P = κ * FloorLaw.density P := by
  have := ScaleLog.pos
  unfold κ FloorLaw.density
  field_simp

theorem law (h : ∀ x, P (T x) ↔ P x) :
    HasSum (fun y : O => if P y.val then beta y.val else 0) (κ * FloorLaw.density P) ∧
    Tendsto (ScaleCount.ratio P) atTop (𝓝 (FloorLaw.density P)) :=
  ⟨by rw [←net_density]; exact compress h,ScaleLimit.density h⟩

theorem classSum (b : ℕ) :
    HasSum (fun y : O => if FloorCanonical.least y.val=b then beta y.val else 0)
      (κ * FloorLaw.mass b) :=
  by
    convert (law (P:=fun x => FloorCanonical.least x=b) (by intro x;dsimp;rw [FloorLaw.stable])).1 using 1
    funext y
    by_cases g : FloorCanonical.least y.val=b <;> simp [g]

theorem all (h : ∀ x, P (T x) ↔ P x) :
    (∑' y : ℕ, if y%2=1 ∧ P y then beta y else 0) = κ * FloorLaw.density P := by
  have e := (law h).1.tsum_eq
  let A := {y : ℕ | y%2=1}
  let f := fun y => if P y then beta y else 0
  change (∑' y : A, f y.val) = _ at e
  rw [tsum_subtype A f] at e
  rw [←e]
  apply tsum_congr
  intro y
  by_cases p : y%2=1 <;> simp [A,f,Set.indicator,p]


theorem oddPaid : Summable (fun y : ℕ => if y%2=1 then beta y else 0) := by
  let A := {y : ℕ | y%2=1}
  have e : Summable (A.indicator beta) :=
    (summable_subtype_iff_indicator (s:=A) (f:=beta)).mp paid
  refine e.congr ?_
  intro y
  by_cases p : y%2=1 <;> simp [A,Set.indicator,p]

#print axioms absolute
#print axioms budget
#print axioms law
#print axioms classSum
#print axioms all
#print axioms oddPaid
end
end ProfileClass
