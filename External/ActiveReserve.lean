import ActiveSeries
namespace ActiveWalk
noncomputable section
theorem envelope (f : S → ℝ) (N : ℕ) :
    ∃ B : ℝ, 0≤B ∧ ∀ d : ℤ, d.natAbs≤N → f (0,d)≤B := by
  induction N with
  | zero =>
    refine ⟨max 0 (f (0,0)),le_max_left _ _,?_⟩
    intro d e;rw [show d=0 by omega];exact le_max_right _ _
  | succ N ih =>
    obtain ⟨B,p,h⟩ := ih
    refine ⟨max B (max (f (0,N+1)) (f (0,-(N+1)))),p.trans (le_max_left _ _),?_⟩
    intro d e
    rcases (show d.natAbs≤N ∨ d=N+1 ∨ d= -(N+1) by omega) with r|r|r
    · exact (h _ r).trans (le_max_left _ _)
    · rw [r];exact (le_max_left _ _).trans (le_max_right _ _)
    · rw [r];exact (le_max_right _ _).trans (le_max_right _ _)

theorem capped (N : ℕ) : ∃ (B : ℝ) (f : S → ℝ), 0≤B ∧ (∀ s, f s≤B) ∧ f dead=0 ∧
    Bank f ∧ ∀ d : ℤ, d≠0 → d.natAbs≤N → mean f (0,d)+1≤f (0,d) := by
  obtain ⟨g,h,w⟩ := reserve N
  obtain ⟨B,p,u⟩ := envelope g N
  let f (s : S) := if s=dead then 0 else min (g s) B
  have b (s) : f s≤B := by unfold f;split;exact p;exact min_le_right _ _
  have l (s) : f s≤g s := by unfold f;split;exact (h _).1;exact min_le_left _ _
  have m (s) : mean f s ≤ mean g s := by unfold mean;linarith [l (L s),l (R s)]
  refine ⟨B,f,p,b,by simp [f],?_,?_⟩
  · intro s
    by_cases z : s=dead
    · subst s;simp [mean,show L dead=dead by decide,show R dead=dead by decide,f]
    have eq : f s=min (g s) B := if_neg z
    rw [eq]
    exact ⟨le_min (h s).1 p, le_min ((m s).trans (h s).2)
      (by unfold mean;linarith [b (L s), b (R s)])⟩
  · intro d e y
    have z : ((0,d):S)≠dead := by simp [dead,e]
    have eq : f (0,d)=g (0,d) := by simp only [f,if_neg z,min_eq_left (u d y)]
    rw [eq];linarith [m (0,d),w d e y]

structure Budget where
  V : S → ℝ
  B : ℝ
  pos : 1≤B
  free : ∀ s, 0≤V s
  payOne : ∀ s, mean V s + price s ≤ V s
  capOne : ∀ s, V s ≤ psi s + B*live s

theorem existsBudget : Nonempty Budget := by
  obtain ⟨B,f,bp,bd,bz,h,g⟩ := capped (20000000000^2)
  let V (s : S) := psi s + cost s + 250000000*f s
  refine ⟨⟨V,200002400+250000000*B,by linarith,?_,?_,?_⟩⟩
  · intro s
    have p : 0≤psi s := by unfold psi amp;positivity
    have q : 0≤cost s := add_nonneg (tollPos s) (archPos _)
    unfold V;linarith [(h s).1]
  · intro s
    have p : 0≤psi s := by unfold psi amp;positivity
    have q : 0≤cost s := add_nonneg (tollPos s) (archPos _)
    have a := h s
    by_cases z : s=dead
    · subst s;simp only [mean,show L dead=dead by decide,show R dead=dead by decide,price,if_true];linarith
    have w := drift s
    have b := a.2
    unfold mean at b
    rw [price,if_neg z,mean]
    unfold V
    rcases s with ⟨_|j,c⟩
    · simp only [pow_zero] at *
      by_cases t : c.natAbs≤20000000000^2
      · have k := g c (by intro e;subst c;exact z rfl) t
        unfold mean at k
        linarith [zeroPay c]
      · have t' : (20000000000:ℝ)^2≤(c.natAbs:ℝ) := by exact_mod_cast (le_of_not_ge t)
        have e : (20000000000:ℝ)≤psi (0,c) := by
          simp only [psi,amp,pow_zero,one_mul]
          exact (Real.le_sqrt (by norm_num) (by positivity)).mpr t'
        linarith [zeroPay c]
    · simp only at *
      linarith [pay j c]
  
  · intro s
    by_cases z : s=dead
    · subst s
      have d : cost dead=0 := by
        have v : rank 0 0=0 := Nat.eq_zero_of_le_zero (cap 0 0)
        simp [cost,arch,toll,dead,v]
      simp [V,d,bz,live]
    rw [live,if_neg z]
    have e : toll s≤2400*u^s.1 := unit s.1 s.2 s.1 (by omega) (by omega)
    have w := pow_le_one₀ up.le (show u≤1 by norm_num [u]) (n:=s.1)
    unfold V cost arch
    linarith [bd s,pow_pos up s.1]
#print axioms existsBudget
end
end ActiveWalk
