import SiblingHub
namespace HubVariance
open SiblingHub OddCharge Clock24 CrossScale

theorem invariant (F : Nat → Nat) (p : ∀ x, F (T x) = F x) (x k : Nat) :
    F (run x k) = F x := by
  induction k with
  | zero => rfl
  | succ k ih => rw [run,p,ih]

theorem fold (F : Nat → Nat) (p : ∀ x, F (T x) = F x)
    (x w : Nat) (ow : w%2=1) : F (hub x w)=F w := by
  obtain ⟨_,_,_,_,_,d,_,a,_⟩ := valid x w ow
  rw [← invariant F p (hub x w) (d+1),a,invariant F p]

def energy (x y : Nat) := (x-y)*(x-y)+(y-x)*(y-x)
def layer (n a : Nat) := 2*n+2*a+1

theorem control (F : Nat → Nat) (p : ∀ x, F (T x) = F x)
    (x w : Nat) (ow : w%2=1) (bin : ∀ x, F x ≤ 1)
    (miss : Nat) (cert : miss = 0 → ∃ a b, run x a = run (hub x w) b) :
    energy (F x) (F w) ≤ miss := by
  have h := bin x
  have g := bin w
  by_cases z : miss=0
  · obtain ⟨a,b,e⟩ := cert z
    have l : F x=F w := by rw [← invariant F p x a,e,invariant F p,fold F p x w ow]
    simp [energy,l]
  · unfold energy
    rcases (show F x=0 ∨ F x=1 by omega) with r|r <;>
      rcases (show F w=0 ∨ F w=1 by omega) with s|s <;> rw [r,s] <;> omega

def grid (f : Nat → Nat → Nat) (n : Nat) := bill (fun i => bill (f i) n) n

theorem mono (f g : Nat → Nat) (n : Nat) (p : ∀ i<n, f i≤g i) : bill f n ≤ bill g n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [bill,bill]
    exact Nat.add_le_add (ih (fun i h => p i (by omega))) (p n (by omega))

theorem row (f : Nat → Nat) (n x : Nat) (p : ∀ i, f i≤1) (h : x≤1) :
    bill (fun j => energy x (f j)) n + 2*x*bill f n = n*x+bill f n := by
  induction n with
  | zero => simp [bill]
  | succ n ih =>
    have e : energy x (f n)+2*x*f n=x+f n := by
      rcases (show x=0 ∨ x=1 by omega) with u|u <;>
        rcases (show f n=0 ∨ f n=1 by have := p n;omega) with v|v <;> rw [u,v] <;> decide
    rw [bill,bill,Nat.mul_add,Nat.succ_mul n x];omega

theorem binary (f : Nat → Nat) (n : Nat) (p : ∀ i, f i≤1) :
    grid (fun i j => energy (f i) (f j)) n = 2*bill f n*(n-bill f n) := by
  have a : ∀ m, bill (fun i => bill (fun j => energy (f i) (f j)) n) m +
      2*bill f m*bill f n = n*bill f m + m*bill f n := by
    intro m
    induction m with
    | zero => simp [bill]
    | succ m ih =>
      have e := row f n (f m) p (p m)
      rw [bill,bill,Nat.mul_add 2,Nat.add_mul,Nat.mul_add n,Nat.succ_mul m]
      omega
  have e := a n
  change bill (fun i => bill (fun j => energy (f i) (f j)) n) n = _
  rw [Nat.mul_sub,Nat.mul_assoc 2 (bill f n) n,Nat.mul_comm (bill f n) n]
  omega

theorem variance (F : Nat → Nat) (p : ∀ x, F (T x) = F x)
    (n : Nat) (bin : ∀ x, F x ≤ 1) (miss : Nat → Nat → Nat)
    (cert : ∀ i<n, ∀ j<n, miss i j=0 →
      ∃ a b, run (layer n i) a = run (hub (layer n i) (layer n j)) b) :
    let k := bill (fun i => F (layer n i)) n
    2*k*(n-k) ≤ grid miss n := by
  have t := binary (fun i => F (layer n i)) n (fun _ => bin _)
  dsimp only at t ⊢
  rw [← t]
  exact mono _ _ _ (fun i hi => mono _ _ _ (fun j hj =>
    control F p _ _ (by unfold layer;omega) bin _ (cert i hi j hj)))
#print axioms variance
end HubVariance

namespace HubVariance
open SiblingHub OddCharge CrossScale PhaseFork
-- Rows indexed by w, columns by x.
theorem alternative (n r M H : Nat) (i j U V : Nat → Nat)
    (pr : 0<r) (pn : 48*r≤2*n) (cap : (128*r+1)*H ≤ 3*M+4)
    (uv : ∀ a<n, 0<U a ∧ 0<V a)
    (miss off : Nat → Nat → Nat)
    (cert : ∀ a<n, ∀ b<n, miss a b=0 →
      ∃ k l, run (layer n b) k = run (hub (layer n b) (layer n a)) l)
    (covered : ∀ a<n, ∀ b<n, miss a b=0 → off a b=0 →
      Hit i j (layer n a) r (U a) (V a) M H (layer n b))
    (F : Nat → Nat) (p : ∀ x, F (T x) = F x) (bin : ∀ x, F x ≤ 1) :
    let k := bill (fun b => F (layer n b)) n
    2*k*(n-k) ≤ grid miss n ∧ 3*n*n ≤ 8*(grid miss n + grid off n) := by
  constructor
  · have t := binary (fun a => F (layer n a)) n (fun _ => bin _)
    dsimp only at t ⊢
    rw [← t]
    apply mono
    intro a ha
    apply mono
    intro b hb
    change energy (F (layer n a)) (F (layer n b)) ≤ miss a b
    rw [show energy (F (layer n a)) (F (layer n b)) =
        energy (F (layer n b)) (F (layer n a)) by unfold energy;omega]
    exact control F p _ _ (by unfold layer;omega) bin _ (cert a ha b hb)
  · have each (a : Nat) (ha : a<n) : 3*n ≤ 8*(bill (miss a) n + bill (off a) n) := by
      let f := fun b => 1-(miss a b+off a b)
      have e := fiveEighths i j n (layer n a) r (U a) (V a) M H
        (by unfold layer;omega) (uv a ha).1 (uv a ha).2 pr pn cap f (by
          intro b hb
          unfold f
          exact ⟨by omega, fun g => covered a ha b hb (by omega) (by omega)⟩)
      have h : ∀ m, m≤bill f m+bill (miss a) m+bill (off a) m := by
        intro m
        induction m with
        | zero => omega
        | succ m ih =>
          have t : 1≤ f m+miss a m+off a m := by unfold f;omega
          rw [bill,bill,bill];omega
      have := h n
      omega
    have h : ∀ m≤n, 3*n*m ≤ 8*(bill (fun a => bill (miss a) n) m +
        bill (fun a => bill (off a) n) m) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        intro e
        have t := each m e
        have w := ih (by omega)
        rw [Nat.mul_succ,bill,bill];omega
    exact h n (by omega)
#print axioms alternative
end HubVariance
