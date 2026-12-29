import CapClock
import CapSix

/-! Two distinct sources at the same shortcut and Syracuse clocks can
avoid any one prescribed last parent. Both may share the chosen last edge. -/
namespace CapEscape
open Q1Retention CrossScale Clock24 UnitWord CapSix

def source (y avoid x : ℕ) : Prop :=
  0 < x ∧ x%2=1 ∧ ¬3 ∣ x ∧ run x 45=y ∧ odds x 45=13 ∧
  S^[13] x=y ∧ S^[12] x ≠ avoid ∧
  ∃ w : List ℕ, legal y w ∧ w.length=13 ∧ w.sum=45 ∧
    (∀ e ∈ w, 1 ≤ e ∧ e ≤ 6) ∧ endpoint y w=x

theorem choose_two {e : ℕ} (p : 1 ≤ e) (q : e ≤ 6) :
    ∃ d : ℕ, 19 ≤ d ∧ d+1 ≤ 23 ∧ 19 ≤ 45-e-(d+1) ∧ 45-e-d ≤ 23 := by
  exact ⟨max 19 (22-e),by omega,by omega,by omega,by omega⟩

theorem build {y avoid e d : ℕ} (h : valid y e) (a : root y e ≠ avoid)
    (l : 19 ≤ d) (r : d ≤ 23) (p : 19 ≤ 45-e-d) (q : 45-e-d ≤ 23) :
    ∃ w : List ℕ, legal y w ∧ w.sum=45 ∧ (w.take 7).sum=e+d ∧
      source y avoid (endpoint y w) := by
  obtain ⟨lo,hi,_,o,u,s,m,_⟩ := h
  obtain ⟨b,_,ob,ub,_,_,sb,v,lv,nv,tv,fv,bv⟩ :=
    CapClock.actual o (by omega) l r
  obtain ⟨x,px,ox,ux,_,_,sx,w,lw,nw,tw,fw,xw⟩ :=
    CapClock.actual ob ub p q
  have a₀ : legal y [e] := by
    simp [legal,Competition.WordClock.valid,Competition.WordClock.decode,m]
    omega
  have a₁ : endpoint y [e] = root y e := by
    simp [endpoint,Competition.WordClock.decode,Competition.WordClock.undo,m]
  let t := ([e] ++ v) ++ w
  have g : endpoint y ([e] ++ v) = b := by rw [RecordSplit.endpoint_append,a₁,bv]
  have k : endpoint y t = x := by unfold t; rw [RecordSplit.endpoint_append,g,xw]
  have lt : legal y t := by
    unfold t
    rw [RecordSplit.legal_append,g,RecordSplit.legal_append,a₁]
    exact ⟨⟨a₀,lv⟩,lw⟩
  have nt : t.length=13 := by simp [t,nv,nw]
  have st : t.sum=45 := by simp only [t,List.sum_append,List.sum_singleton,tv,tw]; omega
  have dt : (t.take 7).sum=e+d := by
    have eq : ([e] ++ v).length = 7 := by simp [nv]
    rw [←eq]
    simp [t,nv,tv]
  refine ⟨t,lt,st,dt,?_⟩
  rw [k]
  have z : S^[12] x = root y e := by
    rw [show 12=6+6 by decide,Function.iterate_add_apply,sx,sb]
  have z' : S^[13] x = y := by
    rw [show 13=12+1 by decide,Function.iterate_succ_apply',z,s]
  have pt : Competition.WordClock.Path x t.reverse y :=
    k ▸ (show Competition.WordClock.Path (endpoint y t) t.reverse y from
      Competition.WordClock.rebuild y _ lt)
  obtain ⟨rt,ot,_⟩ := Competition.WordClock.pathClock pt
  rw [List.sum_reverse,st] at rt ot
  rw [List.length_reverse,nt] at ot
  refine ⟨px,ox,by omega,rt,ot,z',z ▸ a,t,lt,nt,st,?_,k⟩
  intro i h
  simp only [t,List.mem_append,List.mem_singleton] at h
  rcases h with (rfl|h)|h
  · exact ⟨lo,hi⟩
  · exact fv _ h
  · exact fw _ h

theorem two {y : ℕ} (o : y%2=1) (u : ¬ 3 ∣ y) (avoid : ℕ) :
    ∃ x z : ℕ, x ≠ z ∧ source y avoid x ∧ source y avoid z := by
  obtain ⟨e,h,a⟩ := CapSix.avoid o u avoid
  obtain ⟨d,l,r,p,q⟩ := choose_two h.1 h.2.1
  obtain ⟨v,b,f,c,s⟩ := build h a l (by omega) (by omega) q
  obtain ⟨w,g,k,j,t⟩ := build h a (by omega) r p (by omega)
  refine ⟨_,_,?_,s,t⟩
  intro eq
  have m := UnitWord.injective b g (f.trans k.symm) eq
  rw [m,j] at c
  omega

theorem one {y : ℕ} (o : y%2=1) (u : ¬ 3 ∣ y) (avoid : ℕ) :
    ∃ x, source y avoid x := by
  obtain ⟨x,_,_,s,_⟩ := two o u avoid
  exact ⟨x,s⟩

#print axioms build
#print axioms two
#print axioms one
end CapEscape
