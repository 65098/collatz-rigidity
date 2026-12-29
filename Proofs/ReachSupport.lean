import Proofs.CoverProgress

namespace ReachSupport
open WordClasses CoverProgress FoldShell WordCover OddCharge Clock24 CrossScale
open Classical

def cost (r q d s : Nat) := r^s*q^(d-s)

theorem paired (r q d x : Nat) :
    cost r q (d+1) (odds x (d+1)) +
    cost r q (d+1) (odds (x+2^d) (d+1)) = (r+q)*cost r q d (odds x d) := by
  have g := DeepFork.shadow x 1 d
  simp only [Nat.mul_one] at g
  have t : 3^odds x d%2=1 := by
    generalize odds x d=j
    induction j with
    | zero => decide
    | succ j ih => rw [Nat.pow_succ];omega
  have z := Competition.oddsBound x d
  have v : cost r q (d+1) (odds x d) = q * cost r q d (odds x d) := by
    unfold cost
    rw [show d+1-odds x d=d-odds x d+1 by omega,Nat.pow_succ];ac_rfl
  have u : cost r q (d+1) (odds x d+1) = r * cost r q d (odds x d) := by
    unfold cost
    rw [show d+1-(odds x d+1)=d-odds x d by omega,Nat.pow_succ];ac_rfl
  simp only [odds,g.1,g.2,Nat.add_mul]
  rcases (show run x d % 2=0 ∨ run x d % 2=1 by omega) with a|a
  · rw [a,show (run x d+3^odds x d)%2=1 by omega,Nat.add_zero (odds x d),v,u,Nat.add_comm]
  · rw [a,show (run x d+3^odds x d)%2=0 by omega,Nat.add_zero (odds x d),v,u]

theorem moment (r q d b : Nat) :
    bill (fun i => cost r q d (odds (b+i) d)) (2^d) = (r+q)^d := by
  induction d with
  | zero => simp [bill,cost,odds]
  | succ d ih =>
    rw [Nat.pow_succ 2,Nat.mul_comm _ 2,SeedMass.parts,Nat.pow_succ (r+q),
      Nat.mul_comm _ (r+q),← ih,← TripleAverage.scale]
    apply Competition.sumEq
    intro i _
    rw [← Nat.add_assoc b i,paired]

noncomputable def selected (N d b : Nat) (P : Nat → Prop) :=
  total (keys d b (2^d)) (fun k => bit (P k.2) * (miss (2*N) k.1 * 3^(d-k.2)))

theorem high (N d b r s : Nat) (p : 0<r) :
    r^s * selected N d b (fun j => s≤j) ≤ (r+3)^d := by
  have h (l : List Key) (a : ∀ k∈l, 0<size d b (2^d) k) :
      r^s * total l (fun k => bit (s≤k.2)*(miss (2*N) k.1 * 3^(d-k.2))) ≤
      total l (fun k => cost r 3 d k.2 * size d b (2^d) k) := by
    induction l with
    | nil => simp [total]
    | cons k l ih =>
      rw [total,total,Nat.mul_add]
      apply Nat.add_le_add _ (ih (fun j u => a j (by simp [u])))
      apply Nat.le_trans _ (Nat.le_mul_of_pos_right _ (a k (by simp)))
      by_cases t : s≤k.2
      · unfold cost
        have q := Nat.pow_le_pow_right p t
        unfold miss
        split
        · simp
        · simpa [bit,t] using Nat.mul_le_mul_right (3^(d-k.2)) q
      · simp [bit,t]
  have z := h (keys d b (2^d)) (by
    intro k m
    obtain ⟨i,g,t⟩ := (present _ _ _ _).mp m
    rw [size_eq]
    have u := (member d b (2^d) i k).mpr ⟨g,t⟩
    exact List.length_pos_of_mem u)
  unfold size at z
  rw [weighted d b (2^d) _ (fun k => cost r 3 d k.2)] at z
  simp only [Nat.mul_one,key] at z
  rw [moment] at z
  exact z

theorem fiveEighths (N k b : Nat) :
    5^(5*k)*selected N (8*k) b (fun j => 5*k≤j) ≤ 8^(8*k) :=
  high N (8*k) b 5 (5*k) (by decide)

example : 8^8 * 6 < 5^5*3^8*5 := by decide

theorem splitSupport (N d b s : Nat) :
    support N d b = selected N d b (fun j => j<s) + selected N d b (fun j => s≤j) := by
  unfold support selected
  rw [← totalAdd]
  apply congrArg (total _)
  funext k
  by_cases e : k.2<s
  · simp [bit,e,Nat.not_le_of_lt e]
  · simp [bit,e,Nat.le_of_not_lt e]

theorem highDecay (N k b : Nat) :
    6^k * selected N (8*k) b (fun j => 5*k≤j) ≤ 5^k * 3^(8*k) := by
  have q := Nat.pow_le_pow_left (by decide : 6*8^8 ≤ 5*3^8*5^5) k
  rw [Nat.mul_pow,Nat.mul_pow,Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul,← Nat.pow_mul] at q
  apply Nat.le_of_mul_le_mul_right _ (show 0<5^(5*k) from Nat.pow_pos (by decide))
  rw [Nat.mul_assoc,Nat.mul_comm _ (5^(5*k))]
  exact Nat.le_trans (Nat.mul_le_mul_left _ (fiveEighths N k b)) q

/-- No divisibility restriction on d. -/
theorem highAny (N d b s : Nat) (t : 5*d≤8*s) :
    6^d * (selected N d b (fun j => s≤j))^8 ≤ 5^d * (3^d)^8 := by
  have q := Nat.pow_le_pow_left (by decide : 6*8^8 ≤ 5*3^8*5^5) d
  rw [Nat.mul_pow,Nat.mul_pow,Nat.mul_pow,Nat.pow_right_comm 8 8,
      Nat.pow_right_comm 3 8,← Nat.pow_mul 5 5] at q
  have u := Nat.pow_le_pow_left (high N d b 5 s (by decide)) 8
  rw [Nat.mul_pow,← Nat.pow_mul 5 s,Nat.mul_comm s 8] at u
  apply Nat.le_of_mul_le_mul_right _ (show 0<5^(5*d) from Nat.pow_pos (by decide))
  rw [Nat.mul_assoc,Nat.mul_comm _ (5^(5*d))]
  apply Nat.le_trans _ q
  exact Nat.mul_le_mul_left _ (Nat.le_trans (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right (by decide : 0<5) t)) u)

/-- Count sources rather than image support in a low odd-count tail. -/
noncomputable def lowSources (d b s : Nat) :=
  bill (fun i => bit (odds (b+i) d ≤ s)) (2^d)

theorem lowBound (d b s q : Nat) (p : 0<q) :
    q^(d-s)*lowSources d b s ≤ (1+q)^d := by
  rw [← moment 1 q d b]
  unfold lowSources
  rw [← TripleAverage.scale]
  apply HubVariance.mono
  intro i _
  by_cases e : odds (b+i) d ≤ s
  · simpa [cost,bit,e] using Nat.pow_le_pow_right p (show d-s≤d-odds (b+i) d by omega)
  · simp [bit,e]

theorem lowDecay (d b s : Nat) (t : 3*s≤d) :
    32^d * (lowSources d b s)^3 ≤ 27^d * (2^d)^3 := by
  have u := Nat.pow_le_pow_left (lowBound d b s 2 (by decide)) 3
  rw [Nat.mul_pow,← Nat.pow_mul 2 (d-s),Nat.pow_right_comm (1+2) d 3] at u
  have z := Nat.pow_le_pow_right (by decide : 0<2) (show 2*d≤(d-s)*3 by omega)
  rw [Nat.pow_mul 2 2] at z
  have a : 4^d*(lowSources d b s)^3 ≤ 27^d :=
    Nat.le_trans (Nat.mul_le_mul_right _ z) u
  rw [show 32=8*4 by decide,Nat.mul_pow,Nat.mul_assoc,
      Nat.pow_right_comm 2 d 3,Nat.mul_comm (27^d)]
  exact Nat.mul_le_mul_left _ a

/-- Chernoff bound with a rational tilt. The same theorem controls both tails. -/
theorem sourceTilt (d b s r q : Nat) (hs : s≤d) (P : Nat → Prop)
    (side : ∀ i≤d, P i → (i≤s ∧ r≤q) ∨ (s≤i ∧ q≤r)) :
    r^s*q^(d-s) * bill (fun i => bit (P (odds (b+i) d))) (2^d) ≤ (r+q)^d := by
  rw [← moment r q d b,← TripleAverage.scale]
  apply HubVariance.mono
  intro i _
  let j := odds (b+i) d
  have g : j≤d := Competition.oddsBound _ _
  by_cases e : P j
  · change r^s*q^(d-s)*bit (P j) ≤ cost r q d j
    rw [bit,if_pos e,Nat.mul_one,cost]
    rcases side j g e with ⟨u,v⟩|⟨u,v⟩
    · rw [show r^s=r^j*r^(s-j) by rw [← Nat.pow_add,Nat.add_sub_of_le u],
          show q^(d-j)=q^(s-j)*q^(d-s) by rw [← Nat.pow_add,show s-j+(d-s)=d-j by omega],
          Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left v _))
    · rw [show r^j=r^s*r^(j-s) by rw [← Nat.pow_add,Nat.add_sub_of_le u],
          show q^(d-s)=q^(j-s)*q^(d-j) by rw [← Nat.pow_add,show j-s+(d-j)=d-s by omega],
          Nat.mul_assoc (r^s) (r^(j-s))]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left v _))
  · change _*bit (P j) ≤ _
    simp [bit,e]

/-- Both central-window complements have the same finite decay factor. -/
theorem ninths (k b : Nat) (P : Nat → Prop)
    (side : (∀ j, P j → j≤4*k) ∨ (∀ j, P j → 5*k≤j)) :
    20^k * bill (fun i => bit (P (odds (b+i) (9*k)))) (2^(9*k)) ≤
    19^k * 2^(9*k) := by
  let B := bill (fun i => bit (P (odds (b+i) (9*k)))) (2^(9*k))
  have p : (4^4*5^5)^k*B ≤ (9^9)^k := by
    rw [Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul,← Nat.pow_mul]
    rcases side with u|u
    · have h := sourceTilt (9*k) b (4*k) 4 5 (by omega) P
        (fun i _ e => Or.inl ⟨u i e,by decide⟩)
      rw [show 9*k-4*k=5*k by omega] at h
      exact h
    · have h := sourceTilt (9*k) b (5*k) 5 4 (by omega) P
        (fun i _ e => Or.inr ⟨u i e,by decide⟩)
      rw [show 9*k-5*k=4*k by omega,Nat.mul_comm (5^(5*k))] at h
      exact h
  have q := Nat.pow_le_pow_left (by decide : 20*9^9≤19*2^9*(4^4*5^5)) k
  rw [Nat.mul_pow,Nat.mul_pow,Nat.mul_pow,← Nat.pow_mul 2 9] at q
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (by decide : 0<4^4*5^5) : 0<(4^4*5^5)^k)
  rw [Nat.mul_assoc,Nat.mul_comm _ ((4^4*5^5)^k)]
  exact Nat.le_trans (Nat.mul_le_mul_left _ p) q

end ReachSupport
