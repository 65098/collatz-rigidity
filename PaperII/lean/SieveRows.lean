import SieveOrbit
namespace Q2Audit
open RankAudit RankAudit.Clock Finset
open scoped Classical
noncomputable section
def valid (Y X b d t x : ℕ) : Prop :=
  x ≤ X ∧ x%2=1 ∧ b ≤ clock x t ∧ clock x t ≤ d ∧
  run x t ∈ (shell Y X b d).targets

def lines (Y X b d t : ℕ) : Finset ℕ :=
  (range (X+1)).filter (valid Y X b d t)

theorem memLine {Y X b d t x : ℕ} :
    x ∈ lines Y X b d t ↔ valid Y X b d t x := by
  rw [lines,mem_filter]
  exact ⟨And.right,fun h => ⟨mem_range.mpr (Nat.lt_succ_of_le h.1),h⟩⟩

theorem toTree {Y X b d t x : ℕ} (h : valid Y X b d t x) :
    x ∈ tree (run x t) X b d := by
  obtain ⟨xb,o,hb,hd,ht⟩ := h
  apply mem_tree.mpr
  have e := decode x t
  rw [oddPart_odd x o,oddPart_odd _ (shell_odd ht)] at e
  exact ⟨xb,o,_,hb,hd,e⟩

theorem shellSum {Y X b d : ℕ} (hy : 2 * 3^d * 3^d < Y) (cap : X ≤ Y*2^d)
    (f : ℕ → ℝ) :
    ∑ t ∈ range (3*d+2), ∑ x ∈ lines Y X b d t, f x =
    ∑ y ∈ (shell Y X b d).targets, ∑ x ∈ tree y X b d, f x := by
  rw [sum_sigma' (range _) (lines Y X b d) (fun _ x => f x),
    sum_sigma' _ (fun y => tree y X b d) (fun _ x => f x)]
  refine sum_bij (fun z _ => ⟨run z.2 z.1,z.2⟩) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro z hz
    have h := memLine.mp (mem_sigma.mp hz).2
    exact mem_sigma.mpr ⟨h.2.2.2.2,toTree h⟩
  · rintro ⟨t,x⟩ ht ⟨u,w⟩ hu eq
    have h := memLine.mp (mem_sigma.mp ht).2
    have g := memLine.mp (mem_sigma.mp hu).2
    have e : x = w := congrArg Sigma.snd eq
    subst w
    have e' : run x t = run x u := congrArg Sigma.fst eq
    have yd : Y ≤ run x t := (mem_Ico.mp (mem_filter.mp h.2.2.2.2).1).1
    have q := clockInj (hy.trans_le yd) rfl e'.symm h.2.2.2.1 g.2.2.2.1
    change t = u at q
    subst u
    rfl
  · rintro ⟨y,x⟩ hz
    obtain ⟨ht,hx⟩ := mem_sigma.mp hz
    obtain ⟨l,o,r,hb,hd,he⟩ := mem_tree.mp hx
    obtain ⟨t,runx,ct⟩ := realise x r o
    have eq : run x t = y := runx.trans he
    have yd : Y ≤ y := (mem_Ico.mp (mem_filter.mp ht).1).1
    have td := timeBound hy yd (l.trans cap) (ct.trans_le hd) eq
    refine ⟨⟨t,x⟩,mem_sigma.mpr ⟨mem_range.mpr (by change t < _;omega),
      memLine.mpr ⟨l,o,hb.trans_eq ct.symm,ct.trans_le hd,eq.symm ▸ ht⟩⟩,?_⟩
    exact congrArg (fun k => Sigma.mk (β:=fun _ : ℕ => ℕ) k x) eq

def fiber (Y X b d t z : ℕ) :=
  (range (X+1)).filter fun k => valid Y X b d t (z+2^(t+1)*k)

theorem memFiber {Y X b d t z k : ℕ} :
    k ∈ fiber Y X b d t z ↔ valid Y X b d t (z+2^(t+1)*k) := by
  rw [fiber,mem_filter]
  refine ⟨And.right,fun h => ⟨mem_range.mpr ?_,h⟩⟩
  have := Nat.le_mul_of_pos_left k (by positivity : 0 < 2^(t+1))
  have := h.1
  omega

theorem splitLine (Y X b d t : ℕ) (f : ℕ → ℝ) :
    ∑ z ∈ range (2^(t+1)), ∑ k ∈ fiber Y X b d t z, f (z+2^(t+1)*k) =
      ∑ x ∈ lines Y X b d t, f x := by
  rw [sum_sigma' (range _) (fiber Y X b d t) (fun z k => f (z+2^(t+1)*k))]
  refine sum_bij' (fun z _ => z.1+2^(t+1)*z.2)
    (fun x _ => ⟨x%2^(t+1),x/2^(t+1)⟩) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · exact fun _ h => memLine.mpr (memFiber.mp (mem_sigma.mp h).2)
  · intro x hx
    exact mem_sigma.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by positivity)),memFiber.mpr
      (by simp only [Nat.mod_add_div]; exact memLine.mp hx)⟩
  · rintro ⟨z,k⟩ h
    have l : z < 2^(t+1) := mem_range.mp (mem_sigma.mp h).1
    simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt l,
      Nat.add_mul_div_left _ _ (by positivity : 0 < 2^(t+1)),Nat.div_eq_of_lt l,zero_add]
  · exact fun _ _ => Nat.mod_add_div _ _

end
end Q2Audit
#print axioms Q2Audit.shellSum
