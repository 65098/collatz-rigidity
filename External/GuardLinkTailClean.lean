-- Lean 4.30.0-rc2. Delete complete parent groups touched by any common tail.
import GuardLinkTailReturn
namespace GuardLinkTailClean
open CrossScale Clock24 Finset Classical GuardLinkTailReturn
noncomputable section
variable {C : Type} [Fintype C] {S : Finset ℕ}
def cost (K : ℕ) (C : Type) [Fintype C] (L : ℕ) := K*Fintype.card C*(L+1)

theorem clean (Y : ℕ → ℕ → C → ℕ) (M : ℕ → Finset ℕ) (K : ℕ) (Z : Fin K → ℕ) (P : C → ℕ)
    (e L : ℕ) (h : e≤L)
    (sep : ∀ i∈S,∀ j∈S,i≠j → ∀ x∈M i,∀ y∈M j,∀ c,run (Y i x c) e≠run (Y j y c) e)
    (endAt : ∀ i∈S,∀ x∈M i,∀ c,run (Y i x c) L=P c) :
    ∃ A⊆S,S.card≤A.card+cost K C (L-e) ∧
      ∀ i∈A,∀ x∈M i,∀ c d,∀ t u,u≤e → run (Z c) t≠run (Y i x d) u := by
  let B := fun p : Fin K × C => S.filter fun i => ∃ x∈M i,∃ t,run (Z p.1) t=run (Y i x p.2) e
  have small (p : Fin K × C) : (B p).card≤L-e+1 := by
    have b (i) (I : i∈B p) := (mem_filter.mp I).2
    choose! x m t v using b
    have s : B p⊆S := filter_subset ..
    apply cap (B p) (Z p.1) (L-e) t
    · intro i I j J q
      by_contra ne
      exact sep i (s I) j (s J) ne _ (m i I) _ (m j J) p.2
        ((v i I).symm.trans (q.trans (v j J)))
    intro i I j J
    rw [shifted,shifted,v i I,v j J,←shifted,←shifted,Nat.add_sub_of_le h,
      endAt i (s I) _ (m i I),endAt j (s J) _ (m j J)]
  let W := univ.biUnion B
  have w : W.card≤cost K C (L-e) := by
    apply card_biUnion_le.trans
    apply (sum_le_sum (fun p _ => small p)).trans
    simp [cost]
  refine ⟨S \ W,sdiff_subset,(card_le_card_sdiff_add_card (s:=S) (t:=W)).trans
    (Nat.add_le_add_left w _),?_⟩
  intro i I x X c d t u U E
  obtain ⟨a,b⟩ := mem_sdiff.mp I
  apply b
  refine mem_biUnion.mpr ⟨(c,d),mem_univ _,mem_filter.mpr ⟨a,x,X,t+(e-u),?_⟩⟩
  change run (Z c) _=run (Y i x d) e
  rw [shifted,E,←shifted,Nat.add_sub_of_le U]
#print axioms clean
end
end GuardLinkTailClean
