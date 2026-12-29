-- Lean 4.30.0-rc2. Each of the two arms separately decodes the designated low value.
import GuardLinkRestart
namespace GuardLinkTernary
open GuardLinkRestart GuardDualTable StripTriStamp ForestGateFamily CrossScale Clock24
open IslandRestart OddCharge Finset Classical
noncomputable section
variable {n : ℕ} {D E : Data n} {j k J K : Fin (n+1)}
def key (x m t : ℕ) := run x t%2^(m-t)
def clear (d x t : ℕ) := ∀ i<t, ¬Hit d x i
def valid (z m s d t w : ℕ) :=
  w<2^(m-t) ∧ odds w (m-t)≤s ∧
  run w (m-t)≤z ∧ run w (m-t)%3^odds w (m-t)=z%3^odds w (m-t) ∧
  3^(s-odds w (m-t))*2^d≤2^t
theorem certify {x m t z s d : ℕ} (u : t≤m) (r : run x m=z) (o : odds x m=s)
    (h : Hit d x t) : valid z m s d t (key x m t) := by
  have a := DeepFork.shadow (key x m t) (run x t/2^(m-t)) (m-t)
  unfold key at *
  rw [Nat.mod_add_div] at a
  have b := ChargeLanding.splitOdds x t (m-t)
  rw [Nat.add_sub_of_le u,o,a.1] at b
  have c := a.2
  rw [←shifted,Nat.add_sub_of_le u,r] at c
  refine ⟨Nat.mod_lt _ (by positivity),by omega,by omega,?_,?_⟩
  · rw [c,Nat.add_mul_mod_self_left]
  rw [show s-odds (run x t%2^(m-t)) (m-t)=odds x t by omega]
  exact h
theorem read (a : 2^128≤n) (d : Ok D) (g : Ok E)
    (b : D.h k<D.h j) (f : E.h K<E.h J) (e : D.h k=E.h K) (m : tag D k=tag E K)
    {c t T : ℕ} (u : t≤T) (v : T≤cap n)
    (r : run (X D j+c) T=run (X E J+c) T)
    (o : odds (X D j+c) T=odds (X E J+c) T)
    (p : clear (depth n (D.h k)) (X D j+c) t)
    (q : clear (depth n (D.h k)) (X E J+c) t)
    (w : key (X D j+c) T t=key (X E J+c) T t) : D.v k=E.v K := by
  obtain ⟨h,i⟩ := IslandPortRatioFour.suffix u r o w
  have near {x y : ℕ} (s : clear (depth n (D.h k)) (x+c) t)
      (H : run (x+c) t=run (y+c) t) (I : odds (x+c) t=odds (y+c) t) :
      y≤x+cap n*2^depth n (D.h k) := by
    have B := box s
    unfold top at B
    rw [H,I] at B
    have A := Nat.le_of_mul_le_mul_left ((ordered _ _).trans B) (by positivity : 0<3^odds (y+c) t)
    have := Nat.mul_le_mul_right (2^depth n (D.h k)) (u.trans v)
    omega
  exact force a d g b f e m (near q h.symm i.symm) (near p h i)
theorem existsFirst {x m d : ℕ} (h : Hit d x m) : ∃ t≤m, First d x t := by
  have p : ∃ i, Hit d x i := ⟨m,h⟩
  exact ⟨Nat.find p,Nat.find_min' p h,Nat.find_spec p,fun _ u => Nat.find_min p u⟩
theorem reaches (d : Ok D) (b : D.h k<D.h j) :
    Hit (depth n (D.h k)) (X D j) (D.m j) ∧
    Hit (depth n (D.h k)) (X D j+1) (D.t j) := by
  have x := (mem_filter.mp (StripGateDual.edgeOf (mem_filter.mp (d.2 j).2.1).1)).2.1
  have l := (d.2 k).1.1
  have step {y t z} (lo : 2^D.h j≤y) (h : FloorVisits.Landing (2^height n) y z t) :
      Hit (depth n (D.h k)) y t := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos (height n))
    rw [mul_assoc,←pow_add]
    have H : depth n (D.h k)+height n≤D.h j := by unfold depth height;omega
    exact (Nat.mul_le_mul_left (3^odds y t) ((Nat.pow_le_pow_right (by decide) H).trans lo)).trans
      ((ordered _ _).trans (Nat.mul_le_mul_left _ (h.1.trans_le h.2.1)))
  exact ⟨step x (d.2 j).2.2.1,step (x.trans (Nat.le_succ _)) (d.2 j).2.2.2.1⟩
#print axioms certify
#print axioms read
#print axioms reaches
end
end GuardLinkTernary
