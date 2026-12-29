import FloorAtom

/-! Tightness of the early minimum and simultaneous asynchronous
intersection for all but a vanishing fraction of the starting shell. -/
namespace FloorMeet
open Finset Filter Topology CrossScale Q3ShellCount FloorClock Clock24
noncomputable section
variable {x y h B : ℕ}

def reserve (h : ℕ) := (h+2)/800
def early (h : ℕ) := limit h - reserve h
def low (h x : ℕ) := (range (early h+1)).inf' (by simp) (run x)
def high (h B : ℕ) := (box h).filter fun x => B < low h x

theorem tight (c : ℕ) :
    ∃ b : ℕ, 0<b ∧ ∀ᶠ h : ℕ in atTop, ∀ B ≥ b, c*(high h B).card < 2^h := by
  obtain ⟨b,p,w⟩ := TimedTight.tight c
  obtain ⟨J,v⟩ := eventually_atTop.mp w
  refine ⟨b,p,?_⟩
  filter_upwards [eventually_ge_atTop J] with h d
  intro B l
  have j : TimedTight.deadline (2^h) = early h := by
    rw [TimedTight.deadline,FloorClock.clock,TimedClock.bits,Nat.log2_eq_log_two,
      Nat.log_pow (by decide : 1<2)]
    rfl
  have q : high h B = TimedTight.miss (2^h) B := by
    ext x
    simp [high,low,lt_inf'_iff,TimedTight.miss,TimedPush.avoids,j,box,pow_succ']
  rw [q]
  exact v _ (d.trans Nat.lt_two_pow_self.le) B l

def meet (x y : ℕ) := ∃ i j, run x i = run y j
def byTime (D x y : ℕ) := ∃ i ≤ D, ∃ j ≤ D, run x i = run y j

def ready (B D : ℕ) : Prop :=
  ∀ x ≤ B, ∀ y ≤ B, meet x y → byTime D x y

theorem uniform (B : ℕ) : ∃ K, ready B K := by
  classical
  have s (p : ℕ × ℕ) : ∃ n, meet p.1 p.2 → byTime n p.1 p.2 := by
    by_cases m : meet p.1 p.2
    · obtain ⟨i,j,e⟩ := m
      exact ⟨i+j,fun _ => ⟨i,by omega,j,by omega,e⟩⟩
    exact ⟨0,fun h => (m h).elim⟩
  choose k f using s
  let A := range (B+1) ×ˢ range (B+1)
  refine ⟨A.sup k,?_⟩
  intro x a y b e
  have t : (x,y) ∈ A := mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩
  obtain ⟨i,u,j,v,w⟩ := f (x,y) e
  exact ⟨i,u.trans (le_sup t),j,v.trans (le_sup t),w⟩

theorem tails (e : meet x y) (i j : ℕ) : meet (run x i) (run y j) := by
  obtain ⟨s,t,r⟩ := e
  refine ⟨s+j,t+i,?_⟩
  rw [←shifted,←shifted,show i+(s+j)=s+(i+j) by omega,
    show j+(t+i)=t+(i+j) by omega,shifted x s,shifted y t,r]

def choices (h : ℕ) : Finset ℕ := by
  classical
  exact (range (h+1)).filter fun b => ready b (reserve h)

theorem nonempty (h : ℕ) : (choices h).Nonempty := by
  classical
  refine ⟨0,mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩⟩
  intro u p v q _
  exact ⟨0,Nat.zero_le _,0,Nat.zero_le _,by rw [show u=v by omega]⟩

def cap (h : ℕ) := (choices h).max' (nonempty h)
def exceptional (h : ℕ) := high h (cap h)

theorem grow : Tendsto cap atTop atTop := by
  classical
  apply tendsto_atTop.2
  intro b
  obtain ⟨j,t⟩ := uniform b
  filter_upwards [eventually_ge_atTop (b+800*j)] with h y
  have v : j ≤ reserve h := by unfold reserve; omega
  apply le_max'
  refine mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩
  intro x p z q r
  obtain ⟨m,u,n,w,d⟩ := t x p z q r
  exact ⟨m,u.trans v,n,w.trans v,d⟩

theorem side {x : ℕ} (m : x ∈ box h) (e : x ∉ exceptional h) :
    ∃ j ≤ early h, run x j ≤ cap h := by
  have t : low h x ≤ cap h := le_of_not_gt (fun b => e (mem_filter.mpr ⟨m,b⟩))
  obtain ⟨j,u,v⟩ := exists_mem_eq_inf'
    (show (range (early h+1)).Nonempty by simp) (run x)
  exact ⟨j,Nat.le_of_lt_succ (mem_range.mp u),v.ge.trans t⟩

theorem pair (a : x ∈ box h) (p : x ∉ exceptional h)
    (b : y ∈ box h) (q : y ∉ exceptional h) :
    meet x y ↔ byTime (limit h) x y := by
  classical
  constructor
  · intro e
    obtain ⟨i,r,u⟩ := side a p
    obtain ⟨j,s,v⟩ := side b q
    have t : ready (cap h) (reserve h) :=
      (mem_filter.mp (show cap h ∈ choices h from max'_mem _ _)).2
    obtain ⟨m,w,n,z,d⟩ := t _ u _ v (tails e i j)
    have f : early h + reserve h = limit h := by unfold early reserve limit; omega
    exact ⟨i+m,by omega,j+n,by omega,by rw [shifted x i,shifted y j,d]⟩
  rintro ⟨i,_,j,_,e⟩
  exact ⟨i,j,e⟩

theorem small (c : ℕ) : ∀ᶠ h in atTop, c*(exceptional h).card < 2^h := by
  obtain ⟨b,_,t⟩ := tight c
  filter_upwards [t,grow.eventually (eventually_ge_atTop b)] with h a q
  exact a _ q

theorem null : Tendsto (fun h => ((exceptional h).card:ℝ)/2^h) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε p
  obtain ⟨c,q⟩ := exists_nat_gt (1/ε)
  filter_upwards [small c] with h l
  have u : 0<(c:ℝ) := lt_trans (by positivity) q
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)]
  apply lt_trans _ ((one_div_lt p u).mp q)
  rw [div_lt_div_iff₀ (by positivity) u,one_mul,mul_comm]
  exact_mod_cast l

theorem label_le (h x : ℕ) : FloorAtom.label h x ≤ low h x := by
  obtain ⟨j,u,v⟩ := exists_mem_eq_inf'
    (show (range (early h+1)).Nonempty by simp) (run x)
  unfold low FloorAtom.label
  rw [v]
  exact inf'_le _ (range_mono (Nat.add_le_add_right (Nat.sub_le _ _) 1) u)

#print axioms tight
#print axioms pair
#print axioms null
end
end FloorMeet
