-- Lean 4.30.0-rc2. An explicit online policy: protect rows with the most prior same-key occurrences.
import StripPoolWindow
import IslandPortRatioLotPolicy
namespace StripPoolRank
open StripPoolSample StripPoolPolicy StripPoolBlind StripPoolOnline StripPoolWindow
open IslandPortRatioPoolWord IslandPortRatioPalette IslandPortRatioOrdered
open Finset Classical ForestPoolPairs
noncomputable section
variable {n i : ℕ}
def best {A : Finset ℕ} (s : ℕ → ℕ) (W : Finset ℕ) :=
  ∀ x∈W,∀ z∈A,z∉W → s z≤s x
theorem chooseBest {A : Finset ℕ} {k : ℕ} (s : ℕ → ℕ) (p : k≤A.card) :
    ∃ W⊆A,W.card=k ∧ best (A:=A) s W := by
  obtain ⟨W,u,b⟩ := exists_max_image (A.powersetCard k) (fun W => ∑ x∈W,s x)
    (powersetCard_nonempty.mpr p)
  obtain ⟨t,c⟩ := mem_powersetCard.mp u
  refine ⟨W,t,c,?_⟩
  intro x e z g d
  have a : z∉W.erase x := fun h => d (mem_erase.mp h).2
  have y := b (insert z (W.erase x)) (mem_powersetCard.mpr
    ⟨insert_subset g ((erase_subset ..).trans t),by
      have := card_pos.mpr (show W.Nonempty from ⟨x,e⟩)
      rw [card_insert_of_notMem a,card_erase_of_mem e];omega⟩)
  rw [sum_insert a,←sum_erase_add W s e] at y
  omega

def prior (past : Fin i → Sample n) (P : Pair n) (y : ℕ) := univ.filter fun j =>
  key (peer (past j).1)=key P ∧ y∈words (peer (past j).1)
def freq (past : Fin i → Sample n) (Q : FanData n) (x : ℕ) :=
  (prior past (peer Q) (word (atRow (peer Q) x))).card
def popular (n : ℕ) : Rule n := fun _ past Q W =>
  best (A:=rows (peer Q)) (freq past Q) W
theorem legal (a : 2^128≤n) : allowed (popular n) := by
  intro i _ past Q g
  obtain ⟨W,p,t,_⟩ := can a Q g
  exact chooseBest _ (t ▸ card_le_card p)

def seen (f : ℕ → Sample n) (i y : ℕ) :=
  (range i).filter fun j => key (F f j)=key (F f i) ∧ y∈words (F f j)
theorem read (f : ℕ → Sample n) (i x : ℕ) :
    freq (fun j : Fin i => f j.val) (f i).1 x =
    (seen f i (word (atRow (F f i) x))).card := by
  let y := word (atRow (F f i) x)
  let S := prior (fun j : Fin i => f j.val) (F f i) y
  have e : S.image Fin.val=seen f i y := by
    ext j
    constructor
    · intro t
      obtain ⟨k,u,rfl⟩ := mem_image.mp t
      exact mem_filter.mpr ⟨mem_range.mpr k.isLt,(mem_filter.mp u).2⟩
    intro t
    obtain ⟨k,u⟩ := mem_filter.mp t
    exact mem_image.mpr ⟨⟨j,mem_range.mp k⟩,mem_filter.mpr ⟨mem_univ _,u⟩,rfl⟩
  change S.card=(seen f i y).card
  rw [←e,card_image_of_injective _ Fin.val_injective]

def stops (f : ℕ → Sample n) (i : ℕ) := (rows (F f i)).filter fun x =>
  (pivot (f i).1,x)∈(f i).2
def finalWords (f : ℕ → Sample n) (i : ℕ) :=
  (stops f i).image fun x => word (atRow (F f i) x)
theorem chosen {f : ℕ → Sample n} (u : Chose (popular n) f (count n)) (b : i<count n) :
    (stops f i).card=num n ∧ best (A:=rows (F f i))
      (fun x => (seen f i (word (atRow (F f i) x))).card) (stops f i) := by
  obtain ⟨W,w,c,l,e⟩ := u i b
  have r : (f i).2=(sample (f i).1 W).2 := congrArg Prod.snd e
  have eq : stops f i=W := by
    ext x;unfold stops;rw [r,mem_filter]
    constructor
    · rintro ⟨t,s⟩
      obtain ⟨z,d,h⟩ := mem_image.mp s
      have := (Prod.mk.inj h).2
      rcases mem_insert.mp d with q|q
      · exact ((mem_erase.mp t).1 (this.symm.trans q)).elim
      exact this ▸ q
    intro t
    exact ⟨w t,mem_image.mpr ⟨x,mem_insert_of_mem t,rfl⟩⟩
  rw [eq]
  refine ⟨c,?_⟩
  intro x p z h d
  dsimp only
  rw [←read,←read]
  exact l x p z h d
#print axioms legal
#print axioms chosen
end
end StripPoolRank
