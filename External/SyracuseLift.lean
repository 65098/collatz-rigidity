import SyracusePool
namespace SyracuseLift
open Finset Classical Clock24 CrossScale WordClasses CentralSupport NearLanding NearSites
open PooledSource StoppedVariance PortResidualBand
noncomputable section
variable {n k H b x j c : ℕ}
def A (c : ℕ) := 3200*c+1
def core (n k H c : ℕ) := (normal n H k k).filter fun x =>
  ¬ breach (A c * n.sqrt) x (100*n)

theorem mass (p : 2 ≤ k) (d : 20*k ≤ 100*n) (a : 160*c ≤ k)
    (q : 2^(100*n) ≤ 4*c*(origin n H).card) :
    2^(100*n) ≤ 16*c*(core n k H c).card := by
  have h := NearCriterion.reserve p d (Nat.mul_le_mul_right k a) q
  let R := A c * n.sqrt
  have l : 0 < n := by omega
  have e : 1600*c*n ≤ R*R := by
    have i : 1 ≤ n.sqrt := Nat.le_sqrt.mpr (by omega)
    have y : n ≤ 4*(n.sqrt*n.sqrt) := by
      have u := NearCriterion.sq n
      nlinarith
    unfold R
    rw [mul_mul_mul_comm]
    apply (Nat.mul_le_mul_left (1600*c) y).trans
    rw [←mul_assoc]
    exact Nat.mul_le_mul_right _ (by unfold A;nlinarith)
  let E := (Ico (2^(100*n)) (2^(100*n)+2^(100*n))).filter fun x => breach R x (100*n)
  have sub : normal n H k k ⊆ core n k H c ∪ E := by
    intro x X
    by_cases g : breach R x (100*n)
    · exact mem_union_right _ (mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp X).1).1,g⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨X,g⟩)
  have z : E.card*(R*R) ≤ 100*n*2^(100*n) := maximal _ _ _ _ le_rfl
  have f : 16*c*E.card ≤ 2^(100*n) := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < 100*n)
    linarith only [z,Nat.mul_le_mul_left E.card e]
  linarith only [h,f,Nat.mul_le_mul_left c ((card_le_card sub).trans (card_union_le ..))]

theorem zeros (j x : ℕ) : run (2^j*x) j = x ∧ odds (2^j*x) j = 0 := by
  have h := DeepFork.shadow 0 x j
  have u : run 0 j = 0 ∧ odds 0 j=0 := by
    clear h
    induction j with
    | zero => exact ⟨rfl,rfl⟩
    | succ j ih => simp [odds,run,ih.1,ih.2,T]
  simpa [u.1,u.2] using And.intro h.2 h.1

theorem embed (e : k*k ≤ n) (w : 100*j ≤ k)
    (big : 2^((A c+1)*(A c+1)) ≤ n)
    (X : x ∈ core n k H c) : 2^(100*j)*x ∈ origin (j+n) H := by
  let r := 100*j
  let y := 2^r*x
  let s := odds x (100*n)
  have g := (mem_filter.mp X).2
  obtain ⟨I,_,Y,V⟩ := mem_filter.mp (mem_filter.mp (mem_filter.mp X).1).1
  have l : delta (100*n) s < A c*n.sqrt := lt_of_not_ge fun f => g ⟨_,le_rfl,f⟩
  have u : delta (100*(j+n)) s ≤ (A c+1)*n.sqrt := by
    have i : k ≤ n.sqrt := Nat.le_sqrt.mpr e
    unfold delta at *
    rw [add_mul]
    omega
  have p : (A c+1)*(A c+1) < 2^((A c+1)*(A c+1)) := Nat.lt_two_pow_self
  have a : A c+1 ≤ n.sqrt := Nat.le_sqrt.mpr (by omega)
  have z : n.sqrt*n.sqrt ≤ n := Nat.le_sqrt.mp le_rfl
  have f : delta (100*(j+n)) s ≤ n :=
    u.trans ((Nat.mul_le_mul_right _ a).trans z)
  have log : (A c+1)*(A c+1) ≤ (j+n).log2 :=
    (Nat.le_log2 (by omega : j+n ≠ 0)).mpr (by omega)
  have v : s ∈ bands (j+n) := by
    refine mem_filter.mpr ⟨mem_Icc.mpr (by unfold delta at f;omega),?_⟩
    unfold cost
    apply (Nat.mul_le_mul u u).trans
    rw [mul_mul_mul_comm]
    exact Nat.mul_le_mul (by omega) (by omega)
  have eq : 100*(j+n) = r+100*n := by unfold r;omega
  have i : y ∈ Ico (2^(100*(j+n))) (2^(100*(j+n))+2^(100*(j+n))) := by
    obtain ⟨i1,i2⟩ := mem_Ico.mp I
    rw [eq,pow_add,←mul_add]
    exact mem_Ico.mpr ⟨Nat.mul_le_mul_left _ i1,Nat.mul_lt_mul_of_pos_left i2 (Nat.two_pow_pos _)⟩
  have o : odds y (100*(j+n)) = s := by
    rw [eq,ChargeLanding.splitOdds,(zeros r x).1,(zeros r x).2,zero_add]
  have h : run y (100*(j+n)) = run x (100*n) := by rw [eq,shifted,(zeros r x).1]
  change y ∈ origin (j+n) H
  apply mem_filter.mpr
  rw [h,o]
  refine ⟨i,v,atLayer.mpr ⟨(present ..).mpr ?_,(atLayer.mp Y).2⟩,V⟩
  obtain ⟨u1,u2⟩ := mem_Ico.mp i
  refine ⟨y-2^(100*(j+n)),by omega,?_⟩
  rw [Nat.add_sub_of_le u1,key,h,o]
#print axioms embed
end
end SyracuseLift
