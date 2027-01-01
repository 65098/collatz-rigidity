import Slice
import ActualSet
import Spectrum
import Q3Budget
noncomputable section
namespace Assembly
open scoped Classical
open Finset RankAudit ActualSet
variable {T : Finset ℕ} {P : ℕ}
def base (P : ℕ) (T : Finset ℕ) := large P (units T)
theorem privateBase (ht : Pos T) (hp : 3 ≤ P) (s : Sep P T) :
    Q3Column.Private (fun q : base P T => q.val) := by
  have u (q : base P T) : q.val ∈ T ∧ ¬3 ∣ q.val :=
    mem_filter.mp (mem_filter.mp q.property).1
  refine ⟨fun q => (ht _ (u q).1).ne',?_⟩
  intro q
  obtain ⟨p,pr,gt,dv⟩ := (mem_filter.mp q.property).2
  refine ⟨p,pr,fun e => (not_le_of_gt (lt_of_le_of_lt hp gt))
      (Nat.le_of_dvd (by decide) e),dv,?_⟩
  intro r ne dr
  have e := s _ (u r).1 _ (u q).1 p pr gt dr dv
  rw [core_of_unit (u r).2,core_of_unit (u q).2] at e
  exact ne (Subtype.ext e)

def ht (T : Finset ℕ) (H q : ℕ) :=
  sSup {l : ℕ | l ≤ H ∧ ∀ i < l, q*3^i ∈ T}
theorem spec (T : Finset ℕ) (H q : ℕ) :
    ht T H q ≤ H ∧ ∀ i < ht T H q, q*3^i ∈ T :=
  Nat.sSup_mem (s:={l : ℕ | l ≤ H ∧ ∀ i < l, q*3^i ∈ T})
    ⟨0,Nat.zero_le _,by simp⟩ ⟨H,fun _ h => h.1⟩

def keep (P H : ℕ) (T : Finset ℕ) :=
  points (fun _ => 0) (fun q : base P T => q.val) (fun q => range (ht T H q.val))

theorem sub (P H : ℕ) (T : Finset ℕ) : keep P H T ⊆ T := by
  intro x hx
  simp only [keep,points,mem_biUnion,mem_image,mem_range,zero_add] at hx
  obtain ⟨q,_,i,hi,rfl⟩ := hx
  exact (spec T H q).2 _ hi

theorem layerMem (x h : ℕ) : x ∈ layer T h ↔ x*3^h ∈ T := by
  induction h generalizing x with
  | zero => simp [layer]
  | succ h ih =>
    rw [show layer T (h+1) = slice (layer T h) from Function.iterate_succ_apply' _ _ _,
      mem_slice,ih,pow_succ,show 3*x*3^h=x*(3^h*3) by ring]

theorem removed (htp : Pos T) (hp : 3 ≤ P) (H : ℕ) :
    T.card - (keep P H T).card ≤ (T \ large P T).card + (layer T H).card + (holes T).card*H := by
  let L := (layer T H).image (fun x => x*3^H)
  let D := (holes T ×ˢ range H).image (fun z => z.1*3^z.2)
  have inc : T \ keep P H T ⊆ (T \ large P T) ∪ L ∪ D := by
    intro x hx
    obtain ⟨m,no⟩ := mem_sdiff.mp hx
    by_cases bl : x ∈ large P T
    case neg => exact mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨m,bl⟩))
    let v := x.factorization 3
    let q := core x
    have eq : q*3^v=x := by rw [mul_comm]; exact Nat.ordProj_mul_ordCompl_eq_self x 3
    by_cases big : H ≤ v
    · have e : q*3^(v-H)*3^H=x := by rw [mul_assoc,← pow_add,Nat.sub_add_cancel big,eq]
      exact mem_union_left _ (mem_union_right _ (mem_image.mpr
        ⟨_,(layerMem _ _).mpr (e.symm ▸ m : q*3^(v-H)*3^H ∈ T),e⟩))
    by_cases full : ∀ i < v+1, q*3^i ∈ T
    · have mq : q ∈ base P T := by
        obtain ⟨p,pr,gt,dv⟩ := (mem_filter.mp bl).2
        rw [← eq] at dv
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨by simpa using full 0 (by omega),
          Nat.not_dvd_ordCompl Nat.prime_three (htp _ m).ne'⟩,p,pr,gt,
          (pr.dvd_mul.mp dv).resolve_right (fun d => (not_le_of_gt (hp.trans_lt gt))
            (Nat.le_of_dvd (by decide) (pr.dvd_of_dvd_pow d)))⟩
      have hi : v+1 ≤ ht T H q := le_csSup (show BddAbove {l : ℕ | l ≤ H ∧ ∀ i < l, q*3^i ∈ T}
        from ⟨H,fun _ h => h.1⟩) ⟨by omega,full⟩
      exact (no (mem_biUnion.mpr ⟨⟨q,mq⟩,mem_univ _,mem_image.mpr
        ⟨v,mem_range.mpr hi,by simpa using eq⟩⟩)).elim
    push Not at full
    obtain ⟨i,hi,mi⟩ := full
    let F := (range (v+1)).filter (fun j => q*3^j ∉ T)
    have ne : F.Nonempty := ⟨i,mem_filter.mpr ⟨mem_range.mpr hi,mi⟩⟩
    let j := F.max' ne
    obtain ⟨hj,mj⟩ := mem_filter.mp (F.max'_mem ne)
    have lt : j < v := lt_of_le_of_ne (Nat.le_of_lt_succ (mem_range.mp hj))
      (fun e => mj (by change q*3^j ∈ T; rw [e,eq]; exact m))
    have next : q*3^(j+1) ∈ T := by
      by_contra h
      exact (Nat.lt_irrefl _) (Nat.lt_of_succ_le (F.le_max' _ (mem_filter.mpr
        ⟨mem_range.mpr (by omega),h⟩)))
    have hole : q*3^(j+1) ∈ holes T := by
      rw [pow_succ,← mul_assoc] at next ⊢
      exact mem_filter.mpr ⟨next,dvd_mul_left _ _,by simpa using (show q*3^j ∉ T from mj)⟩
    exact mem_union_right _ (mem_image.mpr ⟨(q*3^(j+1),v-(j+1)),mem_product.mpr
      ⟨hole,mem_range.mpr (by omega)⟩,by dsimp; rw [mul_assoc,← pow_add,Nat.add_sub_of_le lt,eq]⟩)
  rw [← card_sdiff_of_subset (sub P H T)]
  exact (card_le_card inc).trans ((card_union_le _ _).trans
    (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
      (card_image_le.trans (by rw [card_product,card_range]))))
