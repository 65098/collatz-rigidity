import StripLate
import DepthTree

namespace TreeSlab
open SafeSources PrefixMass StripRoom StripScale StripSlab StripJoint
noncomputable section

def middle (S : Finset ℕ) (i n r : ℕ) :=
  (Finset.range (2^n)).filter (fun t => r+2^i*t∈S)

theorem block {h i n x : ℕ} {S : Finset ℕ} (sub : S⊆pool h) (a : x∈S) (b : Rich S h x) (l : i+n≤h)
    (v : 2^h<(h+1)^2*S.card) :
    ∃ r, r%2^i=x%2^i ∧ (∀ t<2^n, 2^h≤r+2^i*t ∧ r+2^i*t<2*2^h) ∧
      2^n < 2*(h+1)^2*(middle S i n r).card := by
  let A := S.filter (fun y => y%2^i=x%2^i)
  let f := fun y : ℕ => y/2^(i+n)
  let Q := 2^(h-(i+n))
  let F := fun j => A.filter (fun y => f y=j)
  have w : Q*2^(i+n)=2^h := by unfold Q;rw [← pow_add,Nat.sub_add_cancel l]
  have s : A.image f ⊆ Finset.Ico Q (2*Q) := by
    intro y u
    obtain ⟨z,t,rfl⟩ := Finset.mem_image.mp u
    obtain ⟨lo,hi⟩ := shell (sub (Finset.mem_filter.mp t).1)
    apply Finset.mem_Ico.mpr
    unfold f
    rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos _),Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _),
      mul_assoc 2 Q,w]
    exact ⟨lo,hi⟩
  have ne : A.Nonempty := ⟨x,Finset.mem_filter.mpr ⟨a,rfl⟩⟩
  obtain ⟨z,hz,best⟩ := Finset.exists_max_image (A.image f) (fun j => (F j).card) (ne.image f)
  have t : A.card ≤ Q*(F z).card := by
    calc
      A.card = ∑ j ∈ A.image f, (F j).card :=
        Finset.card_eq_sum_card_fiberwise (f := f) (fun _ hx => Finset.mem_image_of_mem f hx)
      _ ≤ (A.image f).card • (F z).card := Finset.sum_le_card_nsmul _ _ _ best
      _ ≤ Q*(F z).card := by
        rw [smul_eq_mul]
        apply Nat.mul_le_mul_right
        have u := Finset.card_le_card s
        rw [Nat.card_Ico] at u;omega
  let r := x%2^i + 2^(i+n)*z
  have pair (y : ℕ) : y%2^i+2^(i+n)*(y/2^(i+n))+2^i*(y/2^i%2^n)=y := by
    have v := Nat.mod_add_div y (2^(i+n))
    rw [pow_add,Nat.mod_mul] at v
    rw [pow_add,add_right_comm];exact v
  have inc : (F z).card ≤ (middle S i n r).card := by
    have e (y : ℕ) (k : y∈F z) : r+2^i*(y/2^i%2^n)=y := by
      obtain ⟨u,g⟩ := Finset.mem_filter.mp k
      have e := (Finset.mem_filter.mp u).2
      unfold r;rw [← e,← g];exact pair y
    apply Finset.card_le_card_of_injOn (fun y => y/2^i%2^n)
    · intro y k
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (Nat.two_pow_pos _)),
        (e y k).symm ▸ (Finset.mem_filter.mp (Finset.mem_filter.mp k).1).1⟩
    intro y u Y U d
    have eq := congrArg (fun j => r+2^i*j) d
    exact (e y u).symm.trans (eq.trans (e Y U))
  refine ⟨r,?_,?_,?_⟩
  · unfold r;rw [pow_add,mul_assoc,Nat.add_mul_mod_self_left,Nat.mod_mod]
  · intro y k
    have o := Finset.mem_Ico.mp (s hz)
    have p := Nat.mul_le_mul_right (2^(i+n)) o.1
    have j := Nat.mul_le_mul_right (2^(i+n)) (show z+1≤2*Q by omega)
    rw [Nat.succ_mul,mul_assoc 2 Q,w] at j
    have m := Nat.mul_le_mul_left (2^i) (show y+1≤2^n by omega)
    rw [Nat.mul_succ,← pow_add] at m
    have e := Nat.mod_lt x (Nat.two_pow_pos i)
    rw [w] at p
    unfold r;rw [mul_comm _ z];omega
  · have u : S.card ≤ 2*2^i*A.card := b i (by omega)
    have o := v.trans_le (Nat.mul_le_mul_left _ (u.trans (Nat.mul_le_mul_left _
      (t.trans (Nat.mul_le_mul_left _ inc)))))
    apply Nat.lt_of_mul_lt_mul_left (a:=Q*2^i)
    rw [mul_assoc,← pow_add,w]
    exact o.trans_eq (by ring)

theorem select {h : ℕ} (hp : 6144≤h.log2) (S : Finset ℕ) (sub : S⊆SafeSources.pool h)
    (a : 2^h<(h+1)^2*S.card) :
    ∃ i g r x X, StripInterval.Frame h i g r x X ∧
      2^(size h g)<2*(h+1)^2*(middle S i (size h g) r).card := by
  classical
  have e := unrestricted S h
  have t : 0<S.card := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt a)
  obtain ⟨x,k⟩ := Finset.card_pos.mp (show 0<(S.filter (Rich S h)).card by omega)
  obtain ⟨p0,q⟩ := Finset.mem_filter.mp k
  have p := sub p0
  have hl := high hp
  obtain ⟨i,g,c,d,f,_,u⟩ := room hl p
  have kp := (Finset.mem_filter.mp (Finset.mem_filter.mp p).1).2
  have sh : i≤6*(h/8+IslandLadderLog.step h) := by
    rcases u with y|y
    · exact short hl (fun j => kp.1.2 (.inl j)) y.1
    exact short hl (fun j => kp.1.2 (.inr j)) y.1
  obtain ⟨m,z,w,b⟩ := fits hp c f sh d
  obtain ⟨r,n,a1,v⟩ := TreeSlab.block sub p0 q m a
  have inc : middle S i (size h g) r ⊆ StripSlab.middle h i (size h g) r := by
    intro t ht
    obtain ⟨l,s⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_filter.mpr ⟨l,sub s⟩
  have vp := v.trans_le (Nat.mul_le_mul_left _ (Finset.card_le_card inc))
  rcases u with y|y
  · have st := carry y n.symm (Nat.ModEq.add_right 1 n.symm)
    exact ⟨i,g,r,r,r+1,StripInterval.finite hp
      ⟨c,d,f,m,.inl ⟨rfl,rfl⟩,st,a1,z,w,retain st z w b vp⟩,v⟩
  have st := carry y (Nat.ModEq.add_right 1 n.symm) n.symm
  exact ⟨i,g,r,r+1,r,StripInterval.finite hp
    ⟨c,d,f,m,.inr ⟨rfl,rfl⟩,st,a1,z,w,retain st z w b vp⟩,v⟩

end

open Lean in
run_cmd do
  for (n,deps) in #[
      (`TreeSlab.block, #[`StripSlab.shell]),
      (`TreeSlab.select, #[`TreeSlab.block, `StripInterval.finite, `StripJoint.retain])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end TreeSlab
