-- Lean 4.30.0-rc2. Localised common-source multiplicity.
import IslandPortAbsolute
namespace IslandPortLines
open IslandPortAbsolute IslandPortAverage IslandPortMean StripLines StripTiles
open StripClock IslandPortCharge IslandLadderLog GuardClockReuse IslandRestart
open PrimitiveRoots FloorUnion CrossScale Clock24 OddCharge AdjacentSmall Classical SummitResidue WordCover

theorem witness {h n : ℕ} {p : ℕ × ℕ} {t : Tag} {a : ℝ}
    (l : Fits h n) (s : OnLine h n p t a) :
    ∃ x i j, Route h n x p.1 i ∧ i+span h=t.1+j ∧
      Cell h (step h) (h-(n+step h)) ((h-n).sqrt^2) 1 p.2 j x ∧
      (Good x (h-n) i j → t.2.2≤6*step h+2+385 ∧ 6*step h+2≤t.2.2+385) ∧
      ∀ K X Y I J, step h≤K → 7*K≤n → 4≤K → span h≤2*K →
        Route h n X Y I → I+span h=t.1+J → tile h K x=tile h K X →
        tile n K p.1=tile n K Y → i=I ∧ j=J := by
  obtain ⟨x,i,j,u,g,b,_,e,f,m,_,rfl,o,v⟩ := s
  have r : Route h n x p.1 i := ⟨g.1.1.1,by rw [pow_succ'];omega,b,fun q=>g.2 (.inl q),e⟩
  refine ⟨x,i,j,r,m,f,fun q => shortTag q l e f _ o v,?_⟩
  intro K X Y I J c d k w R M A B
  have := (IslandPortAbsolute.same l r R c d k w A B).1
  omega

theorem close {x z D t : ℕ} (g : err x D t≤384) (w : First D x t) (v : First D z t)
    (e : run x t=run z t) : z≤x+384*2^D := by
  unfold err at g
  rw [div_le_iff₀ (by positivity)] at g
  unfold base at g
  push_cast at g
  have q : top x t≤3^odds x t*(x+384*2^D) := by
    exact_mod_cast (by linarith : (top x t:ℝ)≤3^odds x t*(x+384*2^D))
  unfold top at q
  rw [e,IslandRestart.same w v] at q
  exact Nat.le_of_mul_le_mul_left ((ordered z t).trans q) (by positivity)

def Tight (h k d r side y t x : ℕ) :=
  Cell h k d r side y t x ∧ err (x+side) (d+k) t≤384
noncomputable def price (D r : ℕ) := 385*2^(D-r)*tally (Bad r) (2^r)

theorem tight {h k d r : ℕ} (v : r≤d+k) (side y t N : ℕ) :
    tally (Tight h k d r side y t) N ≤ price (d+k) r := by
  let W := 385*2^(d+k-r)*2^r
  have z : W=385*2^(d+k) := by
    unfold W;rw [mul_assoc,← pow_add,Nat.sub_add_cancel v]
  have size : 384*2^(d+k)<W := by
    rw [z];exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos _)
  have wp : 0<W := by omega
  unfold price
  rw [← repeatCount _ _ (Nat.two_pow_pos _) _,← Nat.one_mul (tally _ W)]
  apply sumCover _ _ (fun j x => Tight h k d r side y t x ∧ j=x%W)
  · intro x _ f
    have l : 2^r∣W := dvd_mul_left _ _
    exact ⟨_,Nat.mod_lt x wp,by rw [Nat.mod_mod_of_dvd _ l];exact f.1.1,f,rfl⟩
  intro j _ _
  apply cover _ (fun _ x => Tight h k d r side y t x ∧ j=x%W)
  · exact fun _ _ g => ⟨0,by decide,g⟩
  rintro i _ x _ u _ ⟨⟨⟨_,_,w,e⟩,g⟩,m⟩ ⟨⟨⟨_,_,w',e'⟩,g'⟩,n⟩
  have l := close g w w' (e.trans e'.symm)
  have q := close g' w' w (e'.trans e.symm)
  have l1 := Nat.mod_add_div x W
  have l2 := Nat.mod_add_div u W
  rcases lt_trichotomy (x/W) (u/W) with f|f|f
  · have j1 := Nat.mul_le_mul_left W f;rw [Nat.mul_succ] at j1;omega
  · rw [f] at l1;omega
  have j1 := Nat.mul_le_mul_left W f;rw [Nat.mul_succ] at j1;omega

def Slice (h n K c y x : ℕ) :=
  tile h K x=c ∧ ∃ i, Route h n x y i ∧ err x (h-n) i≤384

theorem isolated {h n K : ℕ} (p : Fits h n) (o : step h≤K) (l : 7*K≤n)
    (b : 4≤K) (a : span h≤2*K) (c y N : ℕ) :
    tally (Slice h n K c y) N ≤ price (h-n) ((h-n).sqrt^2) := by
  have z := p.2.2
  have e : h-(n+step h)+step h=h-n := by omega
  have v : (h-n).sqrt^2≤h-(n+step h)+step h := by
    rw [e,pow_two];exact Nat.sqrt_le _
  obtain ⟨i,u⟩ : ∃ i, ∀ X, Slice h n K c y X →
      Tight h (step h) (h-(n+step h)) ((h-n).sqrt^2) 0 y i X := by
    by_cases m : ∃ x, Slice h n K c y x
    · obtain ⟨x,t,i,g,_⟩ := m
      refine ⟨i,?_⟩
      rintro X ⟨T,I,G,q⟩
      have w := (IslandPortAbsolute.same p g G o l b a (t.trans T.symm) rfl).1
      subst I
      exact ⟨G.2.2.2.2,by simpa only [add_zero,e] using q⟩
    exact ⟨0,fun X s => (m ⟨X,s⟩).elim⟩
  have w := tight (h:=h) v 0 y i N
  rw [e] at w
  apply le_trans _ w
  unfold tally
  apply HubVariance.mono
  intro X _
  by_cases g : Slice h n K c y X
  · simp [WordCover.bit,g,u X g]
  simp [WordCover.bit,g]

#print axioms witness
#print axioms isolated
end IslandPortLines
