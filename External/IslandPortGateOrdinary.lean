-- Lean 4.30.0-rc2. Ordinary convergent points can also supply a dense separated trace family.
import IslandPortGateCap
import FloorRootDensity
namespace IslandPortGateOrdinary
open ForestGateFamily ForestGateUniversal IslandPortGateNormal IslandPortGateLists
open IslandPortGateDest IslandPortPostFork IslandPortRealMenu CrossScale Clock24 Finset Classical
open GateTest Filter
noncomputable section
def band (n : ℕ) := (range (2^height n+1)).filter fun x => 2^height n<2*x ∧ Converges x
def ordinary (n : ℕ) := band n \ irregular n
theorem ok {n x : ℕ} (m : x∈ordinary n) : x≤2^height n ∧ ready n x := by
  obtain ⟨h,r⟩ := mem_sdiff.mp m
  obtain ⟨u,c,v⟩ := mem_filter.mp h
  have b := Nat.le_of_lt_succ (mem_range.mp u)
  exact ⟨b,fun p => r (mem_filter.mpr ⟨mem_range.mpr (b.trans_lt
    (Nat.pow_lt_pow_right (by decide) (by omega))),p⟩),c,v⟩
def L (n : ℕ) := 2^(height n-lower n)
theorem safe {n x i : ℕ} (a : 20≤n) (p : x∈ordinary n) (b : i≤extra n) :
    Safe (L n) x i := by
  obtain ⟨u,h,c,_⟩ := ok p
  intro j l _
  have v := tall a h c (l.le.trans b)
  apply u.trans
  have e : L n*2^lower n=2^height n := by
    rw [L,← pow_add,Nat.sub_add_cancel (show lower n≤height n from Nat.sub_le ..)]
  exact e.ge.trans (Nat.mul_le_mul_left _ (by omega))
def feeAt (n : ℕ) := 2*(2*(extra n*L n)+1)
theorem collision {n : ℕ} (a : 20≤n) (Z : Finset ℕ) :
    ((ordinary n).filter (fun x => ¬ Disjoint (trace (extra n+1) x) Z)).card ≤
      Z.card*((extra n+1)*(extra n+1))*feeAt n := by
  let D := range (extra n+1)
  let F := fun p : ℕ × ℕ × ℕ => (ordinary n).filter fun x =>
    run x p.2.1=p.1 ∧ odds x p.2.1=p.2.2
  have sub : (ordinary n).filter (fun x => ¬ Disjoint (trace (extra n+1) x) Z) ⊆
      (Z ×ˢ D ×ˢ D).biUnion F := by
    intro x h
    obtain ⟨u,g⟩ := mem_filter.mp h
    obtain ⟨y,r,l⟩ := not_disjoint_iff.mp g
    obtain ⟨i,e,rfl⟩ := mem_image.mp r
    exact mem_biUnion.mpr ⟨(_,i,odds x i),mem_product.mpr
      ⟨l,mem_product.mpr ⟨e,mem_range.mpr ((StripLiftRisk.oddLe _ _).trans_lt (mem_range.mp e))⟩⟩,
      mem_filter.mpr ⟨u,rfl,rfl⟩⟩
  apply (card_le_card sub).trans
  apply card_biUnion_le.trans
  apply (sum_le_card_nsmul _ _ (feeAt n) (fun p e => ?_)).trans_eq
  · rw [smul_eq_mul,card_product,card_product,card_range]
  have t : p.2.1≤extra n := Nat.le_of_lt_succ (mem_range.mp (mem_product.mp (mem_product.mp e).2).1)
  have h : ∀ x∈F p, run x p.2.1=p.1 ∧ odds x p.2.1=p.2.2 :=
    fun _ m => (mem_filter.mp m).2
  have g := IslandPortFanDrop.bound (L:=L n) h
  rw [filter_true_of_mem (fun x m => safe a (mem_filter.mp m).1 t)] at g
  exact g.trans (by unfold feeAt;gcongr)
def bill (n : ℕ) := (extra n+1)*((extra n+1)*(extra n+1))*feeAt n
theorem chooseMany {n : ℕ} (a : 20≤n) (r : ℕ) (v : r*bill n≤(ordinary n).card) :
    ∃ S ⊆ ordinary n, S.card=r ∧
      ∀ x∈S, ∀ y∈S, x≠y → Disjoint (trace (extra n+1) x) (trace (extra n+1) y) := by
  induction r with
  | zero => exact ⟨∅,by simp⟩
  | succ r ih =>
    rw [Nat.succ_mul] at v
    have p : 0<bill n := by unfold bill feeAt;positivity
    obtain ⟨S,s,c,g⟩ := ih (by omega)
    let Z := S.biUnion (trace (extra n+1))
    have t : Z.card≤r*(extra n+1) := by
      apply card_biUnion_le.trans
      apply (sum_le_card_nsmul _ _ (extra n+1) (fun _ _ =>
        card_image_le.trans (card_range _).le)).trans_eq
      rw [smul_eq_mul,c]
    obtain ⟨x,h,m⟩ := not_subset.mp (show ¬ ordinary n⊆(ordinary n).filter
        (fun x => ¬ Disjoint (trace (extra n+1) x) Z) from by
      intro sub
      have q := ((card_le_card sub).trans (collision a Z)).trans
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ t))
      rw [mul_assoc r,mul_assoc r] at q
      change (ordinary n).card≤r*bill n at q
      omega)
    have d : ∀ y∈S, Disjoint (trace (extra n+1) x) (trace (extra n+1) y) := by
      intro y u
      exact Disjoint.mono_right (show trace (extra n+1) y ⊆ Z from fun _ e => mem_biUnion.mpr ⟨y,u,e⟩)
        (of_not_not fun b => m (mem_filter.mpr ⟨h,b⟩))
    have f : x∉S := by
      intro e
      have q : x∈trace (extra n+1) x := mem_image.mpr ⟨0,mem_range.mpr (by omega),rfl⟩
      exact disjoint_left.mp (d x e) q q
    refine ⟨insert x S,insert_subset h s,by rw [card_insert_of_notMem f,c],?_⟩
    intro y u z w ne
    rcases mem_insert.mp u with rfl|uy <;> rcases mem_insert.mp w with rfl|wz
    · contradiction
    · exact d _ wz
    · exact (d _ uy).symm
    exact g _ uy _ wz ne
#print axioms chooseMany
end
end IslandPortGateOrdinary
