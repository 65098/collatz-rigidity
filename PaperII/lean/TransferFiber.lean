import TransferBias
namespace Q3Transfer
open RankAudit RankAudit.Clock Finset Q2Audit
open scoped Classical
noncomputable section

theorem runSmall {z t : ℕ} (h : z < 2^(t+1)) :
    run z t ≤ 3 * 3^clock z t := by
  have e := (boundsRun z t).2
  rw [pow_succ] at h
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2^t)
  nlinarith [Nat.mul_le_mul_left (3^clock z t) h.le]

theorem liftCode (t z k : ℕ) :
    run (z+2^(t+1)*k) t = run z t + 3^clock z t*(2*k) ∧
    clock (z+2^(t+1)*k) t = clock z t := by
  have h := lift_run t z (2*k)
  rwa [←mul_assoc,←pow_succ] at h

theorem fiberGap {Y X b d E r z w : ℕ}
    (hz : z ∈ oddCodes E r) (hw : w ∈ oddCodes E r) :
    (fiber Y X b d (E+1) z).card ≤ (fiber Y X b d (E+1) w).card + 4 := by
  let t := E+1
  let A := 3^(r+1)
  obtain ⟨mz,oz⟩ := mem_filter.mp hz
  obtain ⟨mw,ow⟩ := mem_filter.mp hw
  obtain ⟨az,cz,_⟩ := mem_filter.mp mz
  obtain ⟨aw,cw,pw⟩ := mem_filter.mp mw
  have wz := mem_range.mp aw
  have sz := runSmall (mem_range.mp az)
  have sw := runSmall wz
  rw [cz] at sz
  rw [cw] at sw
  obtain ⟨l,M,g⟩ := fiberInterval (Y:=Y) (X:=X) (b:=b) (d:=d) (z:=z) (show 0<t by omega)
  change (fiber Y X b d t z).card ≤ (fiber Y X b d t w).card + 4
  rw [g,Nat.card_Ico,Nat.add_sub_cancel_left]
  suffices Ico (l+2) (l+M-2) ⊆ fiber Y X b d t w by
    have := card_le_card this
    rw [Nat.card_Ico] at this
    omega
  intro k hk
  obtain ⟨lk,uk⟩ := mem_Ico.mp hk
  have old (j) (a : l ≤ j) (u : j < l+M) :
      z+2^(t+1)*j ≤ X ∧ b ≤ r+1 ∧ r+1 ≤ d ∧
      Y ≤ run z t + A*(2*j) ∧ run z t+A*(2*j) < 2*Y := by
    have s := memFiber.mp (g.symm ▸ mem_Ico.mpr ⟨a,u⟩ : j ∈ fiber Y X b d t z)
    obtain ⟨x,_,v,h,e⟩ := s
    have p := mem_Ico.mp (mem_filter.mp e).1
    rw [(liftCode t z j).1,cz] at p
    rw [(liftCode t z j).2,cz] at v h
    exact ⟨x,v,h,p⟩
  obtain ⟨_,_,_,lo,_⟩ := old (k-2) (by omega) (by omega)
  obtain ⟨x,a,c,_,hi⟩ := old (k+2) (by omega) (by omega)
  apply memFiber.mpr
  unfold valid
  rw [(advance w t k).2,(liftCode t w k).2,cw]
  refine ⟨?_,ow,a,c,mem_filter.mpr ⟨?_,?_,runUnit (by rw [(advance w t k).2,ow])⟩⟩
  · change w < 2^(t+1) at wz
    rw [mul_add] at x
    omega
  · rw [(liftCode t w k).1,cw]
    change run z t ≤ 3*A at sz
    change run w t ≤ 3*A at sw
    apply mem_Ico.mpr
    change Y ≤ run w t + A*(2*k) ∧ run w t + A*(2*k) < 2*Y
    have e : 2*k=2*(k-2)+4 := by omega
    constructor
    · rw [e,mul_add];omega
    · rw [mul_add,mul_add] at hi
      omega
  · rw [(liftCode t w k).1,mul_left_comm (3^_)]
    change run w t%2=1 at pw
    omega
end
end Q3Transfer
#print axioms Q3Transfer.fiberGap
