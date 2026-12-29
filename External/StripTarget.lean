-- Lean 4.30.0-rc2. Small correction windows on the first W fresh digits.
import StripInverse
namespace StripTarget
open IslandRestart OddCharge GuardClockTail CrossScale Clock24 Classical StripPrice
noncomputable section
def depth (W : ℕ) := W/4+1
def factor (W a : ℕ) := W*2^depth W/3^a+1
def cap (W a : ℕ) := (W+1)*factor W a

theorem lower {x W : ℕ} (a : ¬breach W x W) : ∀ i<W, ¬Hit (depth W) x i := by
  intro i l h
  have z : i≤2*odds x i+W/128 := by
    by_contra! n;exact a ⟨i,l.le,.inr n⟩
  have u := Nat.pow_le_pow_left h 12
  rw [mul_pow,← pow_mul,← pow_mul,← pow_mul,mul_comm (odds _ _),pow_mul 3] at u
  have v := (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 2^19≤3^12)
    (odds x i))).trans u
  rw [← pow_mul,← pow_add] at v
  have := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp v
  unfold depth at *;omega

theorem near {W x y : ℕ} (a : ¬breach W x W) (f : run x W=run y W)
    (o : odds x W=odds y W) : y≤x+W*2^depth W := by
  have b := box (lower a)
  unfold top at b
  rw [f,o] at b
  exact Nat.le_of_mul_le_mul_left ((ordered y W).trans b) (by positivity)

theorem fiber {B W r : ℕ} {A : Finset ℕ} (s : ∀ t∈A, ¬breach W (run (r+2^B*t) B) W)
    (y : ℕ) : (A.filter (fun t => run (r+2^B*t) (B+W)=y)).card≤cap W (odds r B) := by
  let F := fun t => run (r+2^B*t) B
  let K := factor W (odds r B)
  have p : 0<K := Nat.succ_pos _
  have e {t u : ℕ} (l : t<u) (m : t%K=u%K) (j : F u≤F t+W*2^depth W) : False := by
    have a := (Nat.modEq_iff_dvd' l.le).mp m
    have b := Nat.le_of_dvd (by omega : 0<u-t) a
    change W*2^depth W/3^odds r B < u-t at b
    have z := (Nat.div_lt_iff_lt_mul (by positivity : 0<3^odds r B)).mp b
    unfold F at j
    rw [(DeepFork.shadow _ _ _).2,(DeepFork.shadow _ _ _).2] at j
    rw [mul_comm (u-t),Nat.mul_sub] at z;omega
  change _ ≤ (W+1)*K
  conv_rhs => rw [← Finset.card_range (W+1),← Finset.card_range K,← Finset.card_product]
  apply Finset.card_le_card_of_injOn (fun t => (odds (F t) W,t%K))
  · intro t _
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr
      (Nat.lt_succ_of_le (StripLiftRisk.oddLe _ _)),Finset.mem_range.mpr (Nat.mod_lt t p)⟩
  intro t a u b d
  have o : odds (F t) W=odds (F u) W := congrArg Prod.fst d
  have v : t%K=u%K := congrArg Prod.snd d
  obtain ⟨g,i⟩ := Finset.mem_filter.mp a
  obtain ⟨G,I⟩ := Finset.mem_filter.mp b
  rw [shifted] at i I
  rcases lt_trichotomy t u with l|l|l
  · exact (e l v (near (s t g) (i.trans I.symm) o)).elim
  · exact l
  exact (e l v.symm (near (s u G) (I.trans i.symm) o.symm)).elim

def price (W a d : ℕ) := cap W a*8*2^((17*d+23)/24)
def hits (r B W d : ℕ) (Y : Finset ℕ) :=
  (Finset.range (2^W)).filter (fun t => run (r+2^B*t) (B+W+d) ∈ Y)

theorem count (r B W d : ℕ) (Y : Finset ℕ) :
    (hits r B W d Y).card ≤ (miss W B r).card + Y.card*price W (odds r B) d := by
  let A := (Finset.range (2^W)).filter (fun t => ¬breach W (run (r+2^B*t) B) W)
  have v : hits r B W d Y ⊆ miss W B r ∪
      A.filter (fun t => run (run (r+2^B*t) (B+W)) d∈Y) := by
    intro t h
    obtain ⟨a,b⟩ := Finset.mem_filter.mp h
    by_cases g : breach W (run (r+2^B*t) B) W
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨a,g⟩)
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨a,g⟩,
      by rwa [← shifted]⟩)
  apply ((Finset.card_le_card v).trans (Finset.card_union_le _ _)).trans
  exact Nat.add_le_add_left (StripInverse.capacity (fiber (A:=A) (B:=B) (W:=W) (r:=r)
    (fun _ h => (Finset.mem_filter.mp h).2)) d Y) _
#print axioms lower
#print axioms fiber
#print axioms count
end
end StripTarget
