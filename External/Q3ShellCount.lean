-- Lean 4.30.0-rc2. Explicit per-shell bound; no orbit assumption is hidden in the count.
import Q3ParityShell
namespace Q3ShellCount
open Finset CrossScale Clock24
abbrev cut (h : ℕ) := Q3ParityShell.cut h
def box (h : ℕ) := Ico (2^h) (2^(h+1))
def dest (h x : ℕ) := run x h

theorem top {x h : ℕ} (p : x∈box h) : run x h<2*3^odds x h := by
  obtain ⟨a,b⟩ := mem_Ico.mp p
  rw [pow_succ] at b
  let z := x-2^h
  have w : x=z+2^h*1 := by unfold z;omega
  have l := PeriodSite.endpoint (v:=z) (t:=h) (by unfold z;omega)
  obtain ⟨e,f⟩ := DeepFork.shadow z 1 h
  rw [w,e,f];omega

theorem low {x h : ℕ} (p : x∈box h) (o : 100*odds x h≤61*h) :
    dest h x<4*2^(cut h) := by
  have z : 3^odds x h<2^(cut h+1) := by
    by_contra! v
    have t := Nat.pow_le_pow_left v 100
    rw [←pow_mul,←pow_mul,mul_comm (odds x h)] at t
    have r := t.trans (Nat.pow_le_pow_right (by decide : 0<3) o)
    rw [pow_mul 3] at r
    have u := r.trans (Nat.pow_le_pow_left (by decide : 3^61≤2^97) h)
    rw [←pow_mul] at u
    have := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp u
    unfold cut Q3ParityShell.cut at this;omega
  rw [pow_succ] at z
  unfold dest;have := top p;omega

theorem image {h : ℕ} {S : Finset ℕ} (s : S⊆box h) :
    (S.image (dest h)).card < 6*2^(cut h) := by
  let B := S.filter fun x => 61*h≤100*odds x h
  have b : B.card < 2^(cut h+1) := by
    apply Q3ParityShell.high (2^h) h
    · intro x X
      obtain ⟨l,u⟩ := mem_Ico.mp (s (mem_filter.mp X).1)
      rw [pow_succ] at u
      omega
    exact fun x X => (mem_filter.mp X).2
  have t : S.image (dest h) ⊆ range (4*2^cut h) ∪ B.image (dest h) := by
    intro y Y
    obtain ⟨x,X,rfl⟩ := mem_image.mp Y
    rcases le_total (100*odds x h) (61*h) with p|p
    · exact mem_union_left _ (mem_range.mpr (low (s X) p))
    exact mem_union_right _ (mem_image_of_mem _ (mem_filter.mpr ⟨X,p⟩))
  have := (card_le_card t).trans ((card_union_le ..).trans (Nat.add_le_add le_rfl card_image_le))
  rw [card_range] at this
  rw [pow_succ] at b
  omega

theorem shell {h : ℕ} {S : Finset ℕ} (s : S⊆box h)
    (inj : Set.InjOn (fun x => run x h) S) : S.card < 6*2^(cut h) := by
  have t := image s
  rw [card_image_of_injOn (show Set.InjOn (dest h) S from inj)] at t
  exact t

theorem slack {h R : ℕ} {S : Finset ℕ} (s : S⊆box h)
    (e : S.card ≤ (S.image (dest h)).card+R) : S.card < 6*2^(cut h)+R :=
  e.trans_lt (Nat.add_lt_add_right (image s) R)

theorem indexed {ι : Type} {h R : ℕ} {S : Finset ι} (x : ι → ℕ)
    (s : ∀ i∈S,x i∈box h) (e : S.card≤(S.image (fun i => run (x i) h)).card+R) :
    S.card<6*2^(cut h)+R := by
  have w : S.image x⊆box h := by
    intro y Y
    obtain ⟨i,I,rfl⟩ := mem_image.mp Y
    exact s i I
  have u := image w
  rw [image_image] at u
  exact e.trans_lt (Nat.add_lt_add_right u R)
#print axioms image
#print axioms shell
#print axioms indexed
end Q3ShellCount
