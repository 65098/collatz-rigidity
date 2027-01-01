import Q3ShellOdd
import TreeAntichain
namespace C2OddTree
open Clock24 CrossScale Q1Retention TreeBalance TreeAntichain
def hit (x q : ℕ) := S^[q] x = 1 ∧ ∀ i < q, S^[i] x ≠ 1

def cut (k : ℕ) (A : Finset ℕ) :=
  ∀ x ∈ A, x%2=1 ∧ x%3≠0 ∧ ∃ q ≥ k, hit x q ∧ ∀ i ≤ q, S^[i] x ∈ A → i=0

theorem mono (x i t : ℕ) (h : i ≤ t) : odds x i ≤ odds x t := by
  have e := ChargeLanding.splitOdds x i (t-i)
  rw [Nat.add_sub_of_le h] at e
  omega

theorem before {x t j : ℕ} (l : x ∈ layer t) (h : odds x j ≤ odds x t) : j ≤ t := by
  by_contra! v
  have a := mono x (t+1) j v
  rw [odds,((mem_layer x t).mp l).1] at a
  omega

theorem first {x t : ℕ} (o : x%2=1) (l : x ∈ layer t) : hit x (odds x t) := by
  obtain ⟨p,g⟩ := (mem_layer x t).mp l
  have e := Q3ShellOdd.project x t
  rw [p,od x o,od 1 (by decide)] at e
  refine ⟨e.symm,?_⟩
  intro i hi r
  obtain ⟨j,h,v,_⟩ := Q3ShellOdd.lift x o i
  have w := before l (j:=j) (by omega)
  have u : j < t := by
    apply lt_of_le_of_ne w
    intro f
    subst j
    omega
  exact g j u (v.trans r)

theorem unique {x i j : ℕ} (h : hit x i) (g : hit x j) : i = j := by
  exact le_antisymm (le_of_not_gt fun l => h.2 _ l g.1) (le_of_not_gt fun l => g.2 _ l h.1)

theorem exact_cut (k : ℕ) (A : Finset ℕ) : far k A ↔ cut k A := by
  constructor
  · intro h x a
    obtain ⟨o,u,t,l,b⟩ := h.2 x a
    refine ⟨o,u,_,b,first o l,?_⟩
    intro i hi v
    obtain ⟨j,g,r,_⟩ := Q3ShellOdd.lift x o i
    have q := h.1.2 x a t l j (before l (g.le.trans hi)) (r.symm ▸ v)
    rw [q,odds] at g
    exact g.symm
  intro h
  have spec (x : ℕ) (m : x ∈ A) : ∃ t, x ∈ layer t ∧ k ≤ odds x t := by
    obtain ⟨o,_,q,b,a,_⟩ := h x m
    obtain ⟨d,_,u,_⟩ := Q3ShellOdd.lift x o q
    have p : ∃ t, run x t = 1 := ⟨d,u.trans a.1⟩
    have l : x ∈ layer (Nat.find p) :=
      (mem_layer _ _).mpr ⟨Nat.find_spec p,fun _ y => Nat.find_min p y⟩
    exact ⟨_,l,by rw [unique (first o l) a];exact b⟩
  refine ⟨⟨?_,?_⟩,fun x m => ⟨(h x m).1,(h x m).2.1,spec x m⟩⟩
  · intro x m
    obtain ⟨t,l,_⟩ := spec x m
    exact member l
  intro x m t l i b v
  obtain ⟨o,_,q,_,a,g⟩ := h x m
  have e := Q3ShellOdd.project x i
  rw [od x o,od _ (h _ v).1] at e
  have z := g (odds x i) ((mono x i t b).trans (unique (first o l) a).le) (e ▸ v)
  by_contra p
  have r := mono x 1 i (by omega)
  simp [odds,run,o,z] at r

#print axioms mono
#print axioms before
#print axioms first
#print axioms unique
#print axioms exact_cut
end C2OddTree
