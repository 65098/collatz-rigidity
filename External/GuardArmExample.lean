-- Lean 4.30.0-rc2. A finite false positive with checked orbit values.
import GuardArmMeter
namespace GuardArmExample
open CrossScale Clock24 ChargeLanding GuardArmLayers GuardArmStrip GateTest
theorem ordinary : Converges 40 ∧ Converges 41 ∧ Strip 6 2 40 ∧ ¬Strip 6 3 40 := by
  have step {n x q : ℕ} (e : run 41 n=x ∧ odds 41 n=q) :
      run 41 (n+1)=T x ∧ odds 41 (n+1)=q+x%2 := by rw [odds,run,e.1,e.2];exact ⟨rfl,rfl⟩
  have a0 : run 41 0=41 ∧ odds 41 0=0 := ⟨rfl,rfl⟩
  have a1 : run 41 1=62 ∧ odds 41 1=1 := step a0
  have a2 : run 41 2=31 ∧ odds 41 2=1 := step a1
  have a3 : run 41 3=47 ∧ odds 41 3=2 := step a2
  have a4 : run 41 4=71 ∧ odds 41 4=3 := step a3
  have a5 : run 41 5=107 ∧ odds 41 5=4 := step a4
  have a6 : run 41 6=161 ∧ odds 41 6=5 := step a5
  have a7 : run 41 7=242 ∧ odds 41 7=6 := step a6
  have a8 : run 41 8=121 ∧ odds 41 8=6 := step a7
  have a9 : run 41 9=182 ∧ odds 41 9=7 := step a8
  have a10 : run 41 10=91 ∧ odds 41 10=7 := step a9
  have a11 : run 41 11=137 ∧ odds 41 11=8 := step a10
  have a12 : run 41 12=206 ∧ odds 41 12=9 := step a11
  have a13 : run 41 13=103 ∧ odds 41 13=9 := step a12
  have a14 : run 41 14=155 ∧ odds 41 14=10 := step a13
  have a15 : run 41 15=233 ∧ odds 41 15=11 := step a14
  have a16 : run 41 16=350 ∧ odds 41 16=12 := step a15
  have a17 : run 41 17=175 ∧ odds 41 17=12 := step a16
  have a18 : run 41 18=263 ∧ odds 41 18=13 := step a17
  have a19 : run 41 19=395 ∧ odds 41 19=14 := step a18
  have a20 : run 41 20=593 ∧ odds 41 20=15 := step a19
  have a21 : run 41 21=890 ∧ odds 41 21=16 := step a20
  have a22 : run 41 22=445 ∧ odds 41 22=16 := step a21
  have a23 : run 41 23=668 ∧ odds 41 23=17 := step a22
  have a24 : run 41 24=334 ∧ odds 41 24=17 := step a23
  have a25 : run 41 25=167 ∧ odds 41 25=17 := step a24
  have a26 : run 41 26=251 ∧ odds 41 26=18 := step a25
  have a27 : run 41 27=377 ∧ odds 41 27=19 := step a26
  have a28 : run 41 28=566 ∧ odds 41 28=20 := step a27
  have a29 : run 41 29=283 ∧ odds 41 29=20 := step a28
  have a30 : run 41 30=425 ∧ odds 41 30=21 := step a29
  have a31 : run 41 31=638 ∧ odds 41 31=22 := step a30
  have a32 : run 41 32=319 ∧ odds 41 32=22 := step a31
  have a33 : run 41 33=479 ∧ odds 41 33=23 := step a32
  have a34 : run 41 34=719 ∧ odds 41 34=24 := step a33
  have a35 : run 41 35=1079 ∧ odds 41 35=25 := step a34
  have a36 : run 41 36=1619 ∧ odds 41 36=26 := step a35
  have a37 : run 41 37=2429 ∧ odds 41 37=27 := step a36
  have a38 : run 41 38=3644 ∧ odds 41 38=28 := step a37
  have a39 : run 41 39=1822 ∧ odds 41 39=28 := step a38
  have a40 : run 41 40=911 ∧ odds 41 40=28 := step a39
  have a41 : run 41 41=1367 ∧ odds 41 41=29 := step a40
  have a42 : run 41 42=2051 ∧ odds 41 42=30 := step a41
  have a43 : run 41 43=3077 ∧ odds 41 43=31 := step a42
  have a44 : run 41 44=4616 ∧ odds 41 44=32 := step a43
  have a45 : run 41 45=2308 ∧ odds 41 45=32 := step a44
  have a46 : run 41 46=1154 ∧ odds 41 46=32 := step a45
  have a47 : run 41 47=577 ∧ odds 41 47=32 := step a46
  have a48 : run 41 48=866 ∧ odds 41 48=33 := step a47
  have a49 : run 41 49=433 ∧ odds 41 49=33 := step a48
  have a50 : run 41 50=650 ∧ odds 41 50=34 := step a49
  have a51 : run 41 51=325 ∧ odds 41 51=34 := step a50
  have a52 : run 41 52=488 ∧ odds 41 52=35 := step a51
  have a53 : run 41 53=244 ∧ odds 41 53=35 := step a52
  have a54 : run 41 54=122 ∧ odds 41 54=35 := step a53
  have a55 : run 41 55=61 ∧ odds 41 55=35 := step a54
  have a56 : run 41 56=92 ∧ odds 41 56=36 := step a55
  have a57 : run 41 57=46 ∧ odds 41 57=36 := step a56
  have a58 : run 41 58=23 ∧ odds 41 58=36 := step a57
  have a59 : run 41 59=35 ∧ odds 41 59=37 := step a58
  have a60 : run 41 60=53 ∧ odds 41 60=38 := step a59
  have a61 : run 41 61=80 ∧ odds 41 61=39 := step a60
  have a62 : run 41 62=40 ∧ odds 41 62=39 := step a61
  have a63 : run 41 63=20 ∧ odds 41 63=39 := step a62
  have a64 : run 41 64=10 ∧ odds 41 64=39 := step a63
  have a65 : run 41 65=5 ∧ odds 41 65=39 := step a64
  have a66 : run 41 66=8 ∧ odds 41 66=40 := step a65
  have a67 : run 41 67=4 ∧ odds 41 67=40 := step a66
  have a68 : run 41 68=2 ∧ odds 41 68=40 := step a67
  have a69 : run 41 69=1 ∧ odds 41 69=40 := step a68
  have a70 : run 41 70=2 ∧ odds 41 70=41 := step a69
  have a71 : run 41 71=1 ∧ odds 41 71=41 := step a70
  have a72 : run 41 72=2 ∧ odds 41 72=42 := step a71
  have a73 : run 41 73=1 ∧ odds 41 73=42 := step a72
  have a74 : run 41 74=2 ∧ odds 41 74=43 := step a73
  have a75 : run 41 75=1 ∧ odds 41 75=43 := step a74
  have a76 : run 41 76=2 ∧ odds 41 76=44 := step a75
  have a77 : run 41 77=1 ∧ odds 41 77=44 := step a76
  have a78 : run 41 78=2 ∧ odds 41 78=45 := step a77
  have a79 : run 41 79=1 ∧ odds 41 79=45 := step a78
  have a80 : run 41 80=2 ∧ odds 41 80=46 := step a79
  have a81 : run 41 81=1 ∧ odds 41 81=46 := step a80
  have a82 : run 41 82=2 ∧ odds 41 82=47 := step a81
  have a83 : run 41 83=1 ∧ odds 41 83=47 := step a82
  have a84 : run 41 84=2 ∧ odds 41 84=48 := step a83
  have a85 : run 41 85=1 ∧ odds 41 85=48 := step a84
  have a86 : run 41 86=2 ∧ odds 41 86=49 := step a85
  have a87 : run 41 87=1 ∧ odds 41 87=49 := step a86
  have a88 : run 41 88=2 ∧ odds 41 88=50 := step a87
  have a89 : run 41 89=1 ∧ odds 41 89=50 := step a88
  have a90 : run 41 90=2 ∧ odds 41 90=51 := step a89
  refine ⟨⟨7,rfl⟩,⟨69,a69.1⟩,?_,?_⟩
  · intro j
    have p := j.isLt
    rcases (by omega : j.val=0 ∨ j.val=1 ∨ j.val=2) with e|e|e
    · rw [e]
      refine ⟨by decide,?_⟩
      have z := splitOdds 41 6 54
      rw [show 6+54=60 by decide,a60.2,a6.2] at z
      change 37*6+20≤8*odds (run 41 6) 54
      omega
    · rw [e]
      refine ⟨by decide,?_⟩
      have z := splitOdds 41 7 63
      rw [show 7+63=70 by decide,a70.2,a7.2] at z
      change 37*7+20≤8*odds (run 41 7) 63
      omega
    · rw [e]
      refine ⟨by decide,?_⟩
      have z := splitOdds 41 8 72
      rw [show 8+72=80 by decide,a80.2,a8.2] at z
      change 37*8+20≤8*odds (run 41 8) 72
      omega
  · intro g
    have u : 37*9+20≤8*odds (run 41 9) 81 := (g ⟨3,by decide⟩).2
    have v := splitOdds 41 9 81
    rw [show 9+81=90 by decide,a90.2,a9.2] at v
    omega
#print axioms ordinary
end GuardArmExample
