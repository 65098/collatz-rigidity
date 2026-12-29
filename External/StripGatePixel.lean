-- Lean 4.30.0-rc2. A label (landing,odd clock) has at most two phase
-- indices globally across ALL source heights at one prescribed precision.
import StripGateClock
namespace StripGatePixel
open StripGateClock StripLandingCell CrossScale Clock24 OddCharge LandingTile MobileLedger
open IslandPortLowShare ForestLiveRate Finset Classical
noncomputable section

def digit (h w x : ℕ) := x/2^(h+1-w)
def phase (h w z t s : ℕ) := (2^t*z)/(3^s * 2^(h+1-w))
def tile (a z s h t : ℕ) := hit (a*(3^s*2^h)) z t

theorem line {a z s h t j u : ℕ} (p : tile a z s h t) (q : tile a z s j u) :
    t+j=u+h := by
  have lift {h t : ℕ} (r : tile a z s h t) (k : ℕ) :
      hit (a*(3^s*2^(h+k))) z (t+k) := by
    obtain ⟨l,v⟩ := r
    rw [hit,pow_add,pow_add,← mul_assoc,← mul_assoc,mul_right_comm _ (2^k) z,
      ← mul_assoc 2]
    rw [← mul_assoc a] at l v
    exact ⟨Nat.mul_le_mul_right _ l,Nat.mul_lt_mul_of_pos_right v (Nat.two_pow_pos _)⟩
  have f := lift q h
  rw [add_comm j h] at f
  exact tileUnique (lift p j) f

theorem same {a z s h t j u w : ℕ} (p : tile a z s h t) (q : tile a z s j u)
    (b : w≤h+1) (c : w≤j+1) : phase h w z t s = phase j w z u s := by
  have e := line p q
  have g (h t k : ℕ) (l : w≤h+1) :
      phase h w z t s = (2^(t+k)*z)/(3^s*2^(h+k+1-w)) := by
    rw [show h+k+1-w=h+1-w+k by omega,pow_add,pow_add,mul_right_comm _ (2^k) z,
      ← mul_assoc, Nat.mul_div_mul_right _ _ (Nat.two_pow_pos k)]
    rfl
  rw [g h t j b,g j u h c,e,add_comm h j]

def code (w a z s : ℕ) :=
  if b : ∃ p : ℕ, ∃ h t, w≤h+1 ∧ tile a z s h t ∧ phase h w z t s=p
    then Classical.choose b else 0

theorem label {w a z s h t : ℕ} (p : tile a z s h t) (b : w≤h+1) :
    phase h w z t s = code w a z s := by
  have v : ∃ p : ℕ, ∃ h t, w≤h+1 ∧ tile a z s h t ∧ phase h w z t s=p :=
    ⟨_,h,t,b,p,rfl⟩
  unfold code;rw [dif_pos v]
  obtain ⟨j,u,c,q,r⟩ := Classical.choose_spec v
  exact (same p q b c).trans r

theorem pin {h w z s t x : ℕ} (p : node h (w+1) z s t x)
    (a : w≤h+1) : phase h w z t s=digit h w x ∨ phase h w z t s=digit h w x+1 := by
  have l := p.2.1
  have f := p.2.2.2.2
  have e := ForkCollision.lossEq x t
  have g : 2^w*loss x t≤3^odds x t*x := by
    rw [← e,pow_succ',mul_assoc] at f
    have n : loss x t ≤ 2^w*loss x t := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
    omega
  have b : loss x t < 3^odds x t*2^(h+1-w) := by
    apply Nat.lt_of_mul_lt_mul_left (a:=2^w)
    rw [mul_left_comm,← pow_add,Nat.add_sub_of_le a]
    exact g.trans_lt (Nat.mul_lt_mul_of_pos_left l (by positivity))
  have r : phase h w z t s = (x+loss x t/3^odds x t)/2^(h+1-w) := by
    rw [phase,← Nat.div_div_eq_div_mul,← p.2.2.1,← p.2.2.2.1]
    change (top x t / 3^odds x t)/_ = _
    rw [← e,Nat.add_mul_div_left _ _ (by positivity),add_comm]
  have m := (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide : 0<3))).mpr
    (show loss x t < 2^(h+1-w)*3^odds x t by rw [mul_comm];exact b)
  have lo := Nat.div_le_div_right (c:=2^(h+1-w))
    (Nat.le_add_right x (loss x t/3^odds x t))
  have hi := Nat.div_le_div_right (c:=2^(h+1-w)) (Nat.add_le_add_left m.le x)
  rw [Nat.add_div_right _ (Nat.two_pow_pos _)] at hi
  unfold digit;omega
def keys (w : ℕ) (Z : Finset (ℕ × ℕ)) :=
  (Z ×ˢ ({1,2}:Finset ℕ)).image fun v => code w v.2 v.1.1 v.1.2
theorem keySize (w : ℕ) (Z : Finset (ℕ × ℕ)) :
    (keys w Z).card ≤ Z.card*2 := by
  apply card_image_le.trans
  rw [card_product,show ({1,2}:Finset ℕ).card=2 by decide]

def admits (b w h x : ℕ) (P : Finset ℕ) :=
  ∃ z t, FloorVisits.Landing (2^b) x z t ∧ phase h w z t (odds x t) ∈ P

def reads (b x : ℕ) (Z : Finset (ℕ × ℕ)) :=
  ∃ z t, FloorVisits.Landing (2^b) x z t ∧ (z,odds x t) ∈ Z

def valid (h b w : ℕ) :=
  1000000≤h ∧ gap h+2≤h/40 ∧ h/20≤b ∧ b≤h/10 ∧ w+1≤span h b

theorem entry {h b w x z t : ℕ} (p : x∈Good h) (v : valid h b w)
    (r : FloorVisits.Landing (2^b) x z t) :
    h<odds x t ∧ t≤6*h ∧ node h (w+1) z (odds x t) t x := by
  obtain ⟨l,g,a,u,d⟩ := v
  obtain ⟨m,y,f,c,e,k⟩ := work l g a u p
  obtain ⟨rfl,rfl⟩ := InverseExit.lowUnique f r
  exact ⟨e,c,k.1,k.2.1,k.2.2.1,rfl,(Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right (by decide) d)).trans k.2.2.2.2⟩

theorem read {h b w x : ℕ} {Z : Finset (ℕ × ℕ)} (p : x∈Good h) (v : valid h b w)
    (r : reads b x Z) : admits b w h x (keys w Z) := by
  obtain ⟨z,t,f,a⟩ := r
  have d := (entry p v f).2.2
  have l : w≤h+1 := by unfold valid span at v;omega
  refine ⟨z,t,f,mem_image.mpr ?_⟩
  have g : 3^odds x t*2^h ≤ 2^t*z := by
    have g := ordered x t
    unfold base top at g
    rw [f.1] at g
    exact (Nat.mul_le_mul_left _ d.1).trans g
  have hit0 : ∃ a∈({1,2}:Finset ℕ), tile a z (odds x t) h t := by
    have s := (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<2)
      (by omega : 1≤w+1))).trans d.2.2.2.2
    change 2*loss x t ≤ top x t at s
    have n := ForkCollision.lossEq x t
    unfold top at s n;rw [f.1] at s n
    have q := Nat.mul_lt_mul_of_pos_left d.2.1 (by positivity : 0<3^odds x t)
    rw [pow_succ' 2,mul_left_comm] at q
    by_cases y : 2^t*z<2*(3^odds x t*2^h)
    · exact ⟨1,by simp,by unfold tile hit;rw [one_mul];exact ⟨g,y⟩⟩
    exact ⟨2,by simp,by unfold tile hit;omega⟩
  obtain ⟨a0,u,r0⟩ := hit0
  exact ⟨((z,odds x t),a0),mem_product.mpr ⟨a,u⟩,(label r0 l).symm⟩

def shade (P : Finset ℕ) := P ∪ (P.image fun v => v-1)
theorem shadeSize (P : Finset ℕ) : (shade P).card ≤ 2*P.card := by
  rw [two_mul]
  exact (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)

theorem locate {h b w x : ℕ} {P : Finset ℕ} (p : x∈Good h) (v : valid h b w)
    (r : admits b w h x P) : digit h w x ∈ shade P := by
  obtain ⟨z,t,f,a⟩ := r
  have d := (entry p v f).2.2
  have l : w≤h+1 := by unfold valid span at v;omega
  rcases pin d l with e|e
  · exact mem_union_left _ (e ▸ a)
  exact mem_union_right _ (mem_image.mpr ⟨_,a,by rw [e,Nat.add_sub_cancel]⟩)

#print axioms same
#print axioms pin
#print axioms keySize
#print axioms entry
#print axioms read
#print axioms locate
end
end StripGatePixel
