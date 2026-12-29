-- Lean 4.19 / 4.30-rc2. Explicit local colour certificates.
import IslandTenBase
namespace IslandTenBase
open IslandRules OrbitBirth
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
private theorem row512_29 (k : Nat) (h : Island (512*k+29)) : Route (512*k+29) := by
  apply Classical.byContradiction
  intro no
  let x := 512*k+29
  obtain ⟨l,r,m⟩ := IslandTenBase.seed k 512 29 h
  have s1 : ink x k 1536 89=1 := (odd x k 512 29).symm.trans m
  have s2 : ink x k 2304 134=1 := (odd x k 768 44).symm.trans s1
  have s3 : ink x k 1152 67=1 := (even x k 1152 67).symm.trans s2
  have s4 : ink x k 1728 101=1 := (odd x k 576 33).symm.trans s3
  have s5 : ink x k 2592 152=1 := (odd x k 864 50).symm.trans s4
  have s6 : ink x k 5184 304=1 := (even x k 2592 152).trans s5
  have s7 : ink x k 10368 608=1 := (even x k 5184 304).trans s6
  have s8 : ink x k 20736 1216=1 := (even x k 10368 608).trans s7
  have s9 : ink x k 41472 2432=1 := (even x k 20736 1216).trans s8
  have s10 : ink x k 27648 1621=1 := (odd x k 13824 810).trans s9
  have s11 : ink x k 55296 3242=1 := (even x k 27648 1621).trans s10
  have s12 : ink x k 36864 2161=1 := (odd x k 18432 1080).trans s11
  have s13 : ink x k 73728 4322=1 := (even x k 36864 2161).trans s12
  have s14 : ink x k 49152 2881=1 := (odd x k 24576 1440).trans s13
  have s16 : ink x k 768 44=0 := (odd x k 256 14).symm.trans l
  have s17 : ink x k 384 22=0 := (even x k 384 22).symm.trans s16
  have s18 : ink x k 192 11=0 := (even x k 192 11).symm.trans s17
  have s19 : ink x k 288 17=0 := (odd x k 96 5).symm.trans s18
  have s20 : ink x k 576 34=0 := (even x k 288 17).trans s19
  have s21 : ink x k 1152 68=0 := (even x k 576 34).trans s20
  have s22 : ink x k 768 45=0 := (odd x k 384 22).trans s21
  have s23 : ink x k 1536 90=0 := (even x k 768 45).trans s22
  have s24 : ink x k 3072 180=0 := (even x k 1536 90).trans s23
  have s25 : ink x k 6144 360=0 := (even x k 3072 180).trans s24
  have s26 : ink x k 12288 720=0 := (even x k 6144 360).trans s25
  have s27 : ink x k 24576 1440=0 := (even x k 12288 720).trans s26
  have s28 : ink x k 24576 1441=1 := IslandRules.right (rule x k 512 29 24576 1440 no (by decide +kernel)) s14 s27 (by decide)
  have s30 : ink x k 1024 60=0 := (even x k 512 30).trans r
  have s31 : ink x k 2048 120=0 := (even x k 1024 60).trans s30
  have s32 : ink x k 4096 240=0 := (even x k 2048 120).trans s31
  have s33 : ink x k 2304 136=0 := (even x k 1152 68).trans s21
  have s34 : ink x k 4608 272=0 := (even x k 2304 136).trans s33
  have s35 : ink x k 3072 181=0 := (odd x k 1536 90).trans s34
  have s36 : ink x k 6144 362=0 := (even x k 3072 181).trans s35
  have s37 : ink x k 4096 241=0 := (odd x k 2048 120).trans s36
  have s38 : ink x k 8192 481=0 := IslandRules.mid (rule x k 512 29 4096 240 no (by decide +kernel)) s32 s37
  have s39 : ink x k 12288 722=0 := (odd x k 4096 240).symm.trans s38
  have s40 : ink x k 6144 361=0 := (even x k 6144 361).symm.trans s39
  have s41 : ink x k 12288 721=0 := IslandRules.mid (rule x k 512 29 6144 360 no (by decide +kernel)) s25 s40
  have s42 : ink x k 24576 1441=0 := IslandRules.mid (rule x k 512 29 12288 720 no (by decide +kernel)) s26 s41
  exact (by decide : 1≠0) (s28.symm.trans s42)
private theorem row512_49 (k : Nat) (h : Island (512*k+49)) : Route (512*k+49) := by
  apply Classical.byContradiction
  intro no
  let x := 512*k+49
  obtain ⟨l,r,m⟩ := IslandTenBase.seed k 512 49 h
  have s1 : ink x k 1536 149=1 := (odd x k 512 49).symm.trans m
  have s2 : ink x k 2304 224=1 := (odd x k 768 74).symm.trans s1
  have s3 : ink x k 1152 112=1 := (even x k 1152 112).symm.trans s2
  have s5 : ink x k 768 74=0 := (odd x k 256 24).symm.trans l
  have s6 : ink x k 384 37=0 := (even x k 384 37).symm.trans s5
  have s7 : ink x k 576 56=0 := (odd x k 192 18).symm.trans s6
  have s8 : ink x k 1152 112=0 := (even x k 576 56).trans s7
  exact (by decide : 1≠0) (s3.symm.trans s8)
private theorem row512_65 (k : Nat) (h : Island (512*k+65)) : Route (512*k+65) := by
  apply Classical.byContradiction
  intro no
  let x := 512*k+65
  obtain ⟨l,r,m⟩ := IslandTenBase.seed k 512 65 h
  have s1 : ink x k 1536 197=1 := (odd x k 512 65).symm.trans m
  have s2 : ink x k 2304 296=1 := (odd x k 768 98).symm.trans s1
  have s3 : ink x k 1152 148=1 := (even x k 1152 148).symm.trans s2
  have s5 : ink x k 768 98=0 := (odd x k 256 32).symm.trans l
  have s6 : ink x k 384 49=0 := (even x k 384 49).symm.trans s5
  have s7 : ink x k 576 74=0 := (odd x k 192 24).symm.trans s6
  have s8 : ink x k 1152 148=0 := (even x k 576 74).trans s7
  exact (by decide : 1≠0) (s3.symm.trans s8)
private theorem row512_99 (k : Nat) (h : Island (512*k+99)) : Route (512*k+99) := by
  apply Classical.byContradiction
  intro no
  let x := 512*k+99
  obtain ⟨l,r,m⟩ := IslandTenBase.seed k 512 99 h
  have s1 : ink x k 1536 299=1 := (odd x k 512 99).symm.trans m
  have s2 : ink x k 2304 449=1 := (odd x k 768 149).symm.trans s1
  have s3 : ink x k 3456 674=1 := (odd x k 1152 224).symm.trans s2
  have s4 : ink x k 1728 337=1 := (even x k 1728 337).symm.trans s3
  have s5 : ink x k 2592 506=1 := (odd x k 864 168).symm.trans s4
  have s6 : ink x k 5184 1012=1 := (even x k 2592 506).trans s5
  have s7 : ink x k 10368 2024=1 := (even x k 5184 1012).trans s6
  have s8 : ink x k 20736 4048=1 := (even x k 10368 2024).trans s7
  have s9 : ink x k 41472 8096=1 := (even x k 20736 4048).trans s8
  have s10 : ink x k 27648 5397=1 := (odd x k 13824 2698).trans s9
  have s11 : ink x k 6912 1349=1 := (odd x k 3456 674).trans s7
  have s12 : ink x k 4608 899=1 := (odd x k 2304 449).trans s11
  have s13 : ink x k 1296 253=1 := (even x k 1296 253).symm.trans s5
  have s14 : ink x k 1944 380=1 := (odd x k 648 126).symm.trans s13
  have s15 : ink x k 3888 760=1 := (even x k 1944 380).trans s14
  have s16 : ink x k 7776 1520=1 := (even x k 3888 760).trans s15
  have s17 : ink x k 5184 1013=1 := (odd x k 2592 506).trans s16
  have s18 : ink x k 10368 2026=1 := (even x k 5184 1013).trans s17
  have s19 : ink x k 20736 4052=1 := (even x k 10368 2026).trans s18
  have s20 : ink x k 13824 2701=1 := (odd x k 6912 1350).trans s19
  have s21 : ink x k 27648 5402=1 := (even x k 13824 2701).trans s20
  have s22 : ink x k 18432 3601=1 := (odd x k 9216 1800).trans s21
  have s23 : ink x k 36864 7202=1 := (even x k 18432 3601).trans s22
  have s24 : ink x k 24576 4801=1 := (odd x k 12288 2400).trans s23
  have s25 : ink x k 49152 9602=1 := (even x k 24576 4801).trans s24
  have s26 : ink x k 32768 6401=1 := (odd x k 16384 3200).trans s25
  have s28 : ink x k 1024 200=0 := (even x k 512 100).trans r
  have s29 : ink x k 2048 400=0 := (even x k 1024 200).trans s28
  have s30 : ink x k 4096 800=0 := (even x k 2048 400).trans s29
  have s31 : ink x k 8192 1600=0 := (even x k 4096 800).trans s30
  have s32 : ink x k 16384 3200=0 := (even x k 8192 1600).trans s31
  have s33 : ink x k 16384 3201=1 := IslandRules.right (rule x k 512 99 16384 3200 no (by decide +kernel)) s26 s32 (by decide)
  have s34 : ink x k 8192 1601=1 := IslandRules.right (rule x k 512 99 8192 1600 no (by decide +kernel)) s33 s31 (by decide)
  have s35 : ink x k 12288 2402=1 := (odd x k 4096 800).symm.trans s34
  have s36 : ink x k 6144 1201=1 := (even x k 6144 1201).symm.trans s35
  have s37 : ink x k 9216 1802=1 := (odd x k 3072 600).symm.trans s36
  have s38 : ink x k 4608 901=1 := (even x k 4608 901).symm.trans s37
  have s39 : ink x k 6912 1352=1 := (odd x k 2304 450).symm.trans s38
  have s40 : ink x k 3456 676=1 := (even x k 3456 676).symm.trans s39
  have s41 : ink x k 1728 338=1 := (even x k 1728 338).symm.trans s40
  have s42 : ink x k 1152 225=1 := (odd x k 576 112).trans s41
  have s43 : ink x k 2304 450=1 := (even x k 1152 225).trans s42
  have s44 : ink x k 4608 900=1 := (even x k 2304 450).trans s43
  have s45 : ink x k 9216 1799=1 := IslandRules.mid (rule x k 512 99 4608 899 no (by decide +kernel)) s12 s44
  have s46 : ink x k 13824 2699=1 := (odd x k 4608 899).symm.trans s45
  have s47 : ink x k 27648 5398=1 := (even x k 13824 2699).trans s46
  have s48 : ink x k 55296 10795=1 := IslandRules.mid (rule x k 512 99 27648 5397 no (by decide +kernel)) s10 s47
  have s49 : ink x k 82944 16193=1 := (odd x k 27648 5397).symm.trans s48
  have s50 : ink x k 124416 24290=1 := (odd x k 41472 8096).symm.trans s49
  have s51 : ink x k 62208 12145=1 := (even x k 62208 12145).symm.trans s50
  have s52 : ink x k 93312 18218=1 := (odd x k 31104 6072).symm.trans s51
  have s53 : ink x k 46656 9109=1 := (even x k 46656 9109).symm.trans s52
  have s54 : ink x k 69984 13664=1 := (odd x k 23328 4554).symm.trans s53
  have s55 : ink x k 34992 6832=1 := (even x k 34992 6832).symm.trans s54
  have s56 : ink x k 17496 3416=1 := (even x k 17496 3416).symm.trans s55
  have s58 : ink x k 768 149=0 := (odd x k 256 49).symm.trans l
  have s59 : ink x k 1152 224=0 := (odd x k 384 74).symm.trans s58
  have s60 : ink x k 2304 448=0 := (even x k 1152 224).trans s59
  have s61 : ink x k 4608 896=0 := (even x k 2304 448).trans s60
  have s62 : ink x k 9216 1792=0 := (even x k 4608 896).trans s61
  have s63 : ink x k 18432 3584=0 := (even x k 9216 1792).trans s62
  have s64 : ink x k 12288 2389=0 := (odd x k 6144 1194).trans s63
  have s65 : ink x k 24576 4778=0 := (even x k 12288 2389).trans s64
  have s66 : ink x k 16384 3185=0 := (odd x k 8192 1592).trans s65
  have s67 : ink x k 2048 398=1 := (even x k 1024 199).trans m
  have s68 : ink x k 4096 796=1 := (even x k 2048 398).trans s67
  have s69 : ink x k 8192 1592=1 := (even x k 4096 796).trans s68
  have s70 : ink x k 8192 1593=0 := IslandRules.right (rule x k 512 99 8192 1592 no (by decide +kernel)) s66 s69 (by decide)
  have s71 : ink x k 12288 2390=0 := (odd x k 4096 796).symm.trans s70
  have s72 : ink x k 6144 1195=0 := (even x k 6144 1195).symm.trans s71
  have s73 : ink x k 9216 1793=0 := (odd x k 3072 597).symm.trans s72
  have s74 : ink x k 13824 2690=0 := (odd x k 4608 896).symm.trans s73
  have s75 : ink x k 6912 1345=0 := (even x k 6912 1345).symm.trans s74
  have s76 : ink x k 10368 2018=0 := (odd x k 3456 672).symm.trans s75
  have s77 : ink x k 5184 1009=0 := (even x k 5184 1009).symm.trans s76
  have s78 : ink x k 7776 1514=0 := (odd x k 2592 504).symm.trans s77
  have s79 : ink x k 15552 3028=0 := (even x k 7776 1514).trans s78
  have s80 : ink x k 31104 6056=0 := (even x k 15552 3028).trans s79
  have s81 : ink x k 20736 4037=0 := (odd x k 10368 2018).trans s80
  have s82 : ink x k 41472 8074=0 := (even x k 20736 4037).trans s81
  have s83 : ink x k 82944 16148=0 := (even x k 41472 8074).trans s82
  have s84 : ink x k 55296 10765=0 := (odd x k 27648 5382).trans s83
  have s85 : ink x k 110592 21530=0 := (even x k 55296 10765).trans s84
  have s86 : ink x k 73728 14353=0 := (odd x k 36864 7176).trans s85
  have s87 : ink x k 147456 28706=0 := (even x k 73728 14353).trans s86
  have s88 : ink x k 98304 19137=0 := (odd x k 49152 9568).trans s87
  have s89 : ink x k 3072 598=1 := (even x k 1536 299).trans s1
  have s90 : ink x k 6144 1196=1 := (even x k 3072 598).trans s89
  have s91 : ink x k 12288 2392=1 := (even x k 6144 1196).trans s90
  have s92 : ink x k 24576 4784=1 := (even x k 12288 2392).trans s91
  have s93 : ink x k 49152 9568=1 := (even x k 24576 4784).trans s92
  have s94 : ink x k 49152 9569=0 := IslandRules.right (rule x k 512 99 49152 9568 no (by decide +kernel)) s88 s93 (by decide)
  have s95 : ink x k 24576 4785=0 := IslandRules.right (rule x k 512 99 24576 4784 no (by decide +kernel)) s94 s92 (by decide)
  have s96 : ink x k 36864 7178=0 := (odd x k 12288 2392).symm.trans s95
  have s97 : ink x k 18432 3589=0 := (even x k 18432 3589).symm.trans s96
  have s98 : ink x k 27648 5384=0 := (odd x k 9216 1794).symm.trans s97
  have s99 : ink x k 13824 2692=0 := (even x k 13824 2692).symm.trans s98
  have s100 : ink x k 6912 1346=0 := (even x k 6912 1346).symm.trans s99
  have s101 : ink x k 3456 673=0 := (even x k 3456 673).symm.trans s100
  have s102 : ink x k 5184 1010=0 := (odd x k 1728 336).symm.trans s101
  have s103 : ink x k 2592 505=0 := (even x k 2592 505).symm.trans s102
  have s104 : ink x k 3888 758=0 := (odd x k 1296 252).symm.trans s103
  have s105 : ink x k 1944 379=0 := (even x k 1944 379).symm.trans s104
  have s106 : ink x k 2916 569=0 := (odd x k 972 189).symm.trans s105
  have s107 : ink x k 4374 854=0 := (odd x k 1458 284).symm.trans s106
  have s108 : ink x k 8748 1708=0 := (even x k 4374 854).trans s107
  have s109 : ink x k 17496 3416=0 := (even x k 8748 1708).trans s108
  exact (by decide : 1≠0) (s56.symm.trans s109)
private theorem row512_125 (k : Nat) (h : Island (512*k+125)) : Route (512*k+125) := by
  apply Classical.byContradiction
  intro no
  let x := 512*k+125
  obtain ⟨l,r,m⟩ := IslandTenBase.seed k 512 125 h
  have s1 : ink x k 1536 377=1 := (odd x k 512 125).symm.trans m
  have s2 : ink x k 2304 566=1 := (odd x k 768 188).symm.trans s1
  have s3 : ink x k 1152 283=1 := (even x k 1152 283).symm.trans s2
  have s4 : ink x k 1728 425=1 := (odd x k 576 141).symm.trans s3
  have s5 : ink x k 2592 638=1 := (odd x k 864 212).symm.trans s4
  have s6 : ink x k 1296 319=1 := (even x k 1296 319).symm.trans s5
  have s7 : ink x k 1944 479=1 := (odd x k 648 159).symm.trans s6
  have s8 : ink x k 3888 958=1 := (even x k 1944 479).trans s7
  have s9 : ink x k 7776 1916=1 := (even x k 3888 958).trans s8
  have s10 : ink x k 5184 1277=1 := (odd x k 2592 638).trans s9
  have s11 : ink x k 3456 851=1 := (odd x k 1728 425).trans s10
  have s12 : ink x k 6912 1702=1 := (even x k 3456 851).trans s11
  have s13 : ink x k 13824 3404=1 := (even x k 6912 1702).trans s12
  have s14 : ink x k 9216 2269=1 := (odd x k 4608 1134).trans s13
  have s15 : ink x k 18432 4538=1 := (even x k 9216 2269).trans s14
  have s17 : ink x k 768 188=0 := (odd x k 256 62).symm.trans l
  have s18 : ink x k 384 94=0 := (even x k 384 94).symm.trans s17
  have s19 : ink x k 192 47=0 := (even x k 192 47).symm.trans s18
  have s20 : ink x k 288 71=0 := (odd x k 96 23).symm.trans s19
  have s21 : ink x k 576 142=0 := (even x k 288 71).trans s20
  have s22 : ink x k 1152 284=0 := (even x k 576 142).trans s21
  have s23 : ink x k 768 189=0 := (odd x k 384 94).trans s22
  have s24 : ink x k 1536 378=0 := (even x k 768 189).trans s23
  have s25 : ink x k 3072 756=0 := (even x k 1536 378).trans s24
  have s26 : ink x k 6144 1512=0 := (even x k 3072 756).trans s25
  have s28 : ink x k 1024 252=0 := (even x k 512 126).trans r
  have s29 : ink x k 2048 504=0 := (even x k 1024 252).trans s28
  have s30 : ink x k 4096 1008=0 := (even x k 2048 504).trans s29
  have s31 : ink x k 2304 568=0 := (even x k 1152 284).trans s22
  have s32 : ink x k 4608 1136=0 := (even x k 2304 568).trans s31
  have s33 : ink x k 3072 757=0 := (odd x k 1536 378).trans s32
  have s34 : ink x k 6144 1514=0 := (even x k 3072 757).trans s33
  have s35 : ink x k 4096 1009=0 := (odd x k 2048 504).trans s34
  have s36 : ink x k 8192 2017=0 := IslandRules.mid (rule x k 512 125 4096 1008 no (by decide +kernel)) s30 s35
  have s37 : ink x k 12288 3026=0 := (odd x k 4096 1008).symm.trans s36
  have s38 : ink x k 6144 1513=0 := (even x k 6144 1513).symm.trans s37
  have s39 : ink x k 12288 3025=0 := IslandRules.mid (rule x k 512 125 6144 1512 no (by decide +kernel)) s26 s38
  have s40 : ink x k 18432 4538=0 := (odd x k 6144 1512).symm.trans s39
  exact (by decide : 1≠0) (s15.symm.trans s40)
private theorem row512_145 (k : Nat) (h : Island (512*k+145)) : Route (512*k+145) := by
  apply Classical.byContradiction
  intro no
  let x := 512*k+145
  obtain ⟨l,r,m⟩ := IslandTenBase.seed k 512 145 h
  have s1 : ink x k 1536 437=1 := (odd x k 512 145).symm.trans m
  have s2 : ink x k 2304 656=1 := (odd x k 768 218).symm.trans s1
  have s3 : ink x k 1152 328=1 := (even x k 1152 328).symm.trans s2
  have s5 : ink x k 768 218=0 := (odd x k 256 72).symm.trans l
  have s6 : ink x k 384 109=0 := (even x k 384 109).symm.trans s5
  have s7 : ink x k 576 164=0 := (odd x k 192 54).symm.trans s6
  have s8 : ink x k 1152 328=0 := (even x k 576 164).trans s7
  exact (by decide : 1≠0) (s3.symm.trans s8)
private theorem row512_157 (k : Nat) (h : Island (512*k+157)) : Route (512*k+157) := by
  apply Classical.byContradiction
  intro no
  let x := 512*k+157
  obtain ⟨l,r,m⟩ := IslandTenBase.seed k 512 157 h
  have s1 : ink x k 1536 473=1 := (odd x k 512 157).symm.trans m
  have s2 : ink x k 2304 710=1 := (odd x k 768 236).symm.trans s1
  have s3 : ink x k 1152 355=1 := (even x k 1152 355).symm.trans s2
  have s4 : ink x k 1728 533=1 := (odd x k 576 177).symm.trans s3
  have s5 : ink x k 2592 800=1 := (odd x k 864 266).symm.trans s4
  have s6 : ink x k 5184 1600=1 := (even x k 2592 800).trans s5
  have s7 : ink x k 10368 3200=1 := (even x k 5184 1600).trans s6
  have s8 : ink x k 20736 6400=1 := (even x k 10368 3200).trans s7
  have s9 : ink x k 41472 12800=1 := (even x k 20736 6400).trans s8
  have s10 : ink x k 27648 8533=1 := (odd x k 13824 4266).trans s9
  have s11 : ink x k 55296 17066=1 := (even x k 27648 8533).trans s10
  have s12 : ink x k 36864 11377=1 := (odd x k 18432 5688).trans s11
  have s13 : ink x k 73728 22754=1 := (even x k 36864 11377).trans s12
  have s14 : ink x k 49152 15169=1 := (odd x k 24576 7584).trans s13
  have s16 : ink x k 768 236=0 := (odd x k 256 78).symm.trans l
  have s17 : ink x k 384 118=0 := (even x k 384 118).symm.trans s16
  have s18 : ink x k 192 59=0 := (even x k 192 59).symm.trans s17
  have s19 : ink x k 288 89=0 := (odd x k 96 29).symm.trans s18
  have s20 : ink x k 576 178=0 := (even x k 288 89).trans s19
  have s21 : ink x k 1152 356=0 := (even x k 576 178).trans s20
  have s22 : ink x k 768 237=0 := (odd x k 384 118).trans s21
  have s23 : ink x k 1536 474=0 := (even x k 768 237).trans s22
  have s24 : ink x k 3072 948=0 := (even x k 1536 474).trans s23
  have s25 : ink x k 6144 1896=0 := (even x k 3072 948).trans s24
  have s26 : ink x k 12288 3792=0 := (even x k 6144 1896).trans s25
  have s27 : ink x k 24576 7584=0 := (even x k 12288 3792).trans s26
  have s28 : ink x k 24576 7585=1 := IslandRules.right (rule x k 512 157 24576 7584 no (by decide +kernel)) s14 s27 (by decide)
  have s30 : ink x k 1024 316=0 := (even x k 512 158).trans r
  have s31 : ink x k 2048 632=0 := (even x k 1024 316).trans s30
  have s32 : ink x k 4096 1264=0 := (even x k 2048 632).trans s31
  have s33 : ink x k 2304 712=0 := (even x k 1152 356).trans s21
  have s34 : ink x k 4608 1424=0 := (even x k 2304 712).trans s33
  have s35 : ink x k 3072 949=0 := (odd x k 1536 474).trans s34
  have s36 : ink x k 6144 1898=0 := (even x k 3072 949).trans s35
  have s37 : ink x k 4096 1265=0 := (odd x k 2048 632).trans s36
  have s38 : ink x k 8192 2529=0 := IslandRules.mid (rule x k 512 157 4096 1264 no (by decide +kernel)) s32 s37
  have s39 : ink x k 12288 3794=0 := (odd x k 4096 1264).symm.trans s38
  have s40 : ink x k 6144 1897=0 := (even x k 6144 1897).symm.trans s39
  have s41 : ink x k 12288 3793=0 := IslandRules.mid (rule x k 512 157 6144 1896 no (by decide +kernel)) s25 s40
  have s42 : ink x k 24576 7585=0 := IslandRules.mid (rule x k 512 157 12288 3792 no (by decide +kernel)) s26 s41
  exact (by decide : 1≠0) (s28.symm.trans s42)
private theorem row512_177 (k : Nat) (h : Island (512*k+177)) : Route (512*k+177) := by
  apply Classical.byContradiction
  intro no
  let x := 512*k+177
  obtain ⟨l,r,m⟩ := IslandTenBase.seed k 512 177 h
  have s1 : ink x k 1536 533=1 := (odd x k 512 177).symm.trans m
  have s2 : ink x k 2304 800=1 := (odd x k 768 266).symm.trans s1
  have s3 : ink x k 1152 400=1 := (even x k 1152 400).symm.trans s2
  have s5 : ink x k 768 266=0 := (odd x k 256 88).symm.trans l
  have s6 : ink x k 384 133=0 := (even x k 384 133).symm.trans s5
  have s7 : ink x k 576 200=0 := (odd x k 192 66).symm.trans s6
  have s8 : ink x k 1152 400=0 := (even x k 576 200).trans s7
  exact (by decide : 1≠0) (s3.symm.trans s8)
private theorem row512_189 (k : Nat) (h : Island (512*k+189)) : Route (512*k+189) := by
  apply Classical.byContradiction
  intro no
  let x := 512*k+189
  obtain ⟨l,r,m⟩ := IslandTenBase.seed k 512 189 h
  have s1 : ink x k 1536 569=1 := (odd x k 512 189).symm.trans m
  have s2 : ink x k 2304 854=1 := (odd x k 768 284).symm.trans s1
  have s3 : ink x k 1152 427=1 := (even x k 1152 427).symm.trans s2
  have s4 : ink x k 1728 641=1 := (odd x k 576 213).symm.trans s3
  have s5 : ink x k 2592 962=1 := (odd x k 864 320).symm.trans s4
  have s6 : ink x k 1296 481=1 := (even x k 1296 481).symm.trans s5
  have s7 : ink x k 1944 722=1 := (odd x k 648 240).symm.trans s6
  have s8 : ink x k 3888 1444=1 := (even x k 1944 722).trans s7
  have s9 : ink x k 7776 2888=1 := (even x k 3888 1444).trans s8
  have s10 : ink x k 5184 1925=1 := (odd x k 2592 962).trans s9
  have s11 : ink x k 3456 1283=1 := (odd x k 1728 641).trans s10
  have s12 : ink x k 6912 2566=1 := (even x k 3456 1283).trans s11
  have s13 : ink x k 13824 5132=1 := (even x k 6912 2566).trans s12
  have s14 : ink x k 9216 3421=1 := (odd x k 4608 1710).trans s13
  have s15 : ink x k 18432 6842=1 := (even x k 9216 3421).trans s14
  have s17 : ink x k 768 284=0 := (odd x k 256 94).symm.trans l
  have s18 : ink x k 384 142=0 := (even x k 384 142).symm.trans s17
  have s19 : ink x k 192 71=0 := (even x k 192 71).symm.trans s18
  have s20 : ink x k 288 107=0 := (odd x k 96 35).symm.trans s19
  have s21 : ink x k 576 214=0 := (even x k 288 107).trans s20
  have s22 : ink x k 1152 428=0 := (even x k 576 214).trans s21
  have s23 : ink x k 768 285=0 := (odd x k 384 142).trans s22
  have s24 : ink x k 1536 570=0 := (even x k 768 285).trans s23
  have s25 : ink x k 3072 1140=0 := (even x k 1536 570).trans s24
  have s26 : ink x k 6144 2280=0 := (even x k 3072 1140).trans s25
  have s28 : ink x k 1024 380=0 := (even x k 512 190).trans r
  have s29 : ink x k 2048 760=0 := (even x k 1024 380).trans s28
  have s30 : ink x k 4096 1520=0 := (even x k 2048 760).trans s29
  have s31 : ink x k 2304 856=0 := (even x k 1152 428).trans s22
  have s32 : ink x k 4608 1712=0 := (even x k 2304 856).trans s31
  have s33 : ink x k 3072 1141=0 := (odd x k 1536 570).trans s32
  have s34 : ink x k 6144 2282=0 := (even x k 3072 1141).trans s33
  have s35 : ink x k 4096 1521=0 := (odd x k 2048 760).trans s34
  have s36 : ink x k 8192 3041=0 := IslandRules.mid (rule x k 512 189 4096 1520 no (by decide +kernel)) s30 s35
  have s37 : ink x k 12288 4562=0 := (odd x k 4096 1520).symm.trans s36
  have s38 : ink x k 6144 2281=0 := (even x k 6144 2281).symm.trans s37
  have s39 : ink x k 12288 4561=0 := IslandRules.mid (rule x k 512 189 6144 2280 no (by decide +kernel)) s26 s38
  have s40 : ink x k 18432 6842=0 := (odd x k 6144 2280).symm.trans s39
  exact (by decide : 1≠0) (s15.symm.trans s40)
private theorem row512_209 (k : Nat) (h : Island (512*k+209)) : Route (512*k+209) := by
  apply Classical.byContradiction
  intro no
  let x := 512*k+209
  obtain ⟨l,r,m⟩ := IslandTenBase.seed k 512 209 h
  have s1 : ink x k 1536 629=1 := (odd x k 512 209).symm.trans m
  have s2 : ink x k 2304 944=1 := (odd x k 768 314).symm.trans s1
  have s3 : ink x k 1152 472=1 := (even x k 1152 472).symm.trans s2
  have s5 : ink x k 768 314=0 := (odd x k 256 104).symm.trans l
  have s6 : ink x k 384 157=0 := (even x k 384 157).symm.trans s5
  have s7 : ink x k 576 236=0 := (odd x k 192 78).symm.trans s6
  have s8 : ink x k 1152 472=0 := (even x k 576 236).trans s7
  exact (by decide : 1≠0) (s3.symm.trans s8)
private theorem row512_237 (k : Nat) (h : Island (512*k+237)) : Route (512*k+237) := by
  apply Classical.byContradiction
  intro no
  let x := 512*k+237
  obtain ⟨l,r,m⟩ := IslandTenBase.seed k 512 237 h
  have s1 : ink x k 768 356=0 := (odd x k 256 118).symm.trans l
  have s2 : ink x k 384 178=0 := (even x k 384 178).symm.trans s1
  have s3 : ink x k 192 89=0 := (even x k 192 89).symm.trans s2
  have s4 : ink x k 288 134=0 := (odd x k 96 44).symm.trans s3
  have s5 : ink x k 144 67=0 := (even x k 144 67).symm.trans s4
  have s6 : ink x k 216 101=0 := (odd x k 72 33).symm.trans s5
  have s7 : ink x k 324 152=0 := (odd x k 108 50).symm.trans s6
  have s8 : ink x k 162 76=0 := (even x k 162 76).symm.trans s7
  have s9 : ink x k 81 38=0 := (even x k 81 38).symm.trans s8
  have s10 : ink x k 54 25=0 := (odd x k 27 12).trans s9
  have s11 : ink x k 108 50=0 := (even x k 54 25).trans s10
  have s12 : ink x k 216 100=0 := (even x k 108 50).trans s11
  have s13 : ink x k 432 200=0 := (even x k 216 100).trans s12
  have s14 : ink x k 864 400=0 := (even x k 432 200).trans s13
  have s15 : ink x k 1728 800=0 := (even x k 864 400).trans s14
  have s16 : ink x k 3456 1600=0 := (even x k 1728 800).trans s15
  have s17 : ink x k 6912 3200=0 := (even x k 3456 1600).trans s16
  have s18 : ink x k 13824 6400=0 := (even x k 6912 3200).trans s17
  have s19 : ink x k 27648 12800=0 := (even x k 13824 6400).trans s18
  have s20 : ink x k 18432 8533=0 := (odd x k 9216 4266).trans s19
  have s21 : ink x k 36864 17066=0 := (even x k 18432 8533).trans s20
  have s22 : ink x k 24576 11377=0 := (odd x k 12288 5688).trans s21
  have s24 : ink x k 1536 713=1 := (odd x k 512 237).symm.trans m
  have s25 : ink x k 2304 1070=1 := (odd x k 768 356).symm.trans s24
  have s26 : ink x k 1152 535=1 := (even x k 1152 535).symm.trans s25
  have s27 : ink x k 1728 803=1 := (odd x k 576 267).symm.trans s26
  have s28 : ink x k 2592 1205=1 := (odd x k 864 401).symm.trans s27
  have s29 : ink x k 3888 1808=1 := (odd x k 1296 602).symm.trans s28
  have s30 : ink x k 1944 904=1 := (even x k 1944 904).symm.trans s29
  have s31 : ink x k 972 452=1 := (even x k 972 452).symm.trans s30
  have s32 : ink x k 648 301=1 := (odd x k 324 150).trans s31
  have s33 : ink x k 1296 602=1 := (even x k 648 301).trans s32
  have s34 : ink x k 864 401=1 := (odd x k 432 200).trans s33
  have s35 : ink x k 576 267=1 := (odd x k 288 133).trans s34
  have s36 : ink x k 1152 534=1 := (even x k 576 267).trans s35
  have s37 : ink x k 2304 1068=1 := (even x k 1152 534).trans s36
  have s38 : ink x k 4608 2136=1 := (even x k 2304 1068).trans s37
  have s39 : ink x k 9216 4272=1 := (even x k 4608 2136).trans s38
  have s40 : ink x k 18432 8544=1 := (even x k 9216 4272).trans s39
  have s41 : ink x k 1728 802=1 := (even x k 864 401).trans s34
  have s42 : ink x k 3456 1604=1 := (even x k 1728 802).trans s41
  have s43 : ink x k 2304 1069=1 := (odd x k 1152 534).trans s42
  have s44 : ink x k 4608 2138=1 := (even x k 2304 1069).trans s43
  have s45 : ink x k 3072 1425=1 := (odd x k 1536 712).trans s44
  have s46 : ink x k 6144 2850=1 := (even x k 3072 1425).trans s45
  have s47 : ink x k 12288 5700=1 := (even x k 6144 2850).trans s46
  have s48 : ink x k 24576 11400=1 := (even x k 12288 5700).trans s47
  have s49 : ink x k 2048 950=1 := (even x k 1024 475).trans m
  have s50 : ink x k 4096 1900=1 := (even x k 2048 950).trans s49
  have s51 : ink x k 8192 3800=1 := (even x k 4096 1900).trans s50
  have s52 : ink x k 16384 7600=1 := (even x k 8192 3800).trans s51
  have s53 : ink x k 6912 3208=1 := (even x k 3456 1604).trans s42
  have s54 : ink x k 13824 6416=1 := (even x k 6912 3208).trans s53
  have s55 : ink x k 9216 4277=1 := (odd x k 4608 2138).trans s54
  have s56 : ink x k 6144 2851=1 := (odd x k 3072 1425).trans s55
  have s57 : ink x k 12288 5702=1 := (even x k 6144 2851).trans s56
  have s58 : ink x k 8192 3801=1 := (odd x k 4096 1900).trans s57
  have s59 : ink x k 16384 7601=1 := IslandRules.mid (rule x k 512 237 8192 3800 no (by decide +kernel)) s51 s58
  have s60 : ink x k 32768 15201=1 := IslandRules.mid (rule x k 512 237 16384 7600 no (by decide +kernel)) s52 s59
  have s61 : ink x k 49152 22802=1 := (odd x k 16384 7600).symm.trans s60
  have s62 : ink x k 24576 11401=1 := (even x k 24576 11401).symm.trans s61
  have s63 : ink x k 49152 22801=1 := IslandRules.mid (rule x k 512 237 24576 11400 no (by decide +kernel)) s48 s62
  have s64 : ink x k 73728 34202=1 := (odd x k 24576 11400).symm.trans s63
  have s65 : ink x k 36864 17101=1 := (even x k 36864 17101).symm.trans s64
  have s66 : ink x k 55296 25652=1 := (odd x k 18432 8550).symm.trans s65
  have s67 : ink x k 27648 12826=1 := (even x k 27648 12826).symm.trans s66
  have s68 : ink x k 13824 6413=1 := (even x k 13824 6413).symm.trans s67
  have s69 : ink x k 20736 9620=1 := (odd x k 6912 3206).symm.trans s68
  have s70 : ink x k 10368 4810=1 := (even x k 10368 4810).symm.trans s69
  have s71 : ink x k 5184 2405=1 := (even x k 5184 2405).symm.trans s70
  have s72 : ink x k 3456 1603=1 := (odd x k 1728 801).trans s71
  have s73 : ink x k 6912 3206=1 := (even x k 3456 1603).trans s72
  have s74 : ink x k 4608 2137=1 := (odd x k 2304 1068).trans s73
  have s75 : ink x k 9216 4273=1 := IslandRules.mid (rule x k 512 237 4608 2136 no (by decide +kernel)) s38 s74
  have s76 : ink x k 18432 8545=1 := IslandRules.mid (rule x k 512 237 9216 4272 no (by decide +kernel)) s39 s75
  have s77 : ink x k 36864 17089=1 := IslandRules.mid (rule x k 512 237 18432 8544 no (by decide +kernel)) s40 s76
  have s78 : ink x k 55296 25634=1 := (odd x k 18432 8544).symm.trans s77
  have s79 : ink x k 27648 12817=1 := (even x k 27648 12817).symm.trans s78
  have s80 : ink x k 41472 19226=1 := (odd x k 13824 6408).symm.trans s79
  have s81 : ink x k 20736 9613=1 := (even x k 20736 9613).symm.trans s80
  have s82 : ink x k 31104 14420=1 := (odd x k 10368 4806).symm.trans s81
  have s83 : ink x k 15552 7210=1 := (even x k 15552 7210).symm.trans s82
  have s84 : ink x k 7776 3605=1 := (even x k 7776 3605).symm.trans s83
  have s85 : ink x k 11664 5408=1 := (odd x k 3888 1802).symm.trans s84
  have s86 : ink x k 5832 2704=1 := (even x k 5832 2704).symm.trans s85
  have s87 : ink x k 2916 1352=1 := (even x k 2916 1352).symm.trans s86
  have s88 : ink x k 1944 901=1 := (odd x k 972 450).trans s87
  have s89 : ink x k 3888 1802=1 := (even x k 1944 901).trans s88
  have s90 : ink x k 2592 1201=1 := (odd x k 1296 600).trans s89
  have s91 : ink x k 5184 2402=1 := (even x k 2592 1201).trans s90
  have s92 : ink x k 3456 1601=1 := (odd x k 1728 800).trans s91
  have s93 : ink x k 2304 1067=1 := (odd x k 1152 533).trans s92
  have s94 : ink x k 1536 711=1 := (odd x k 768 355).trans s93
  have s95 : ink x k 3072 1422=1 := (even x k 1536 711).trans s94
  have s96 : ink x k 6144 2844=1 := (even x k 3072 1422).trans s95
  have s97 : ink x k 12288 5688=1 := (even x k 6144 2844).trans s96
  have s98 : ink x k 12288 5689=0 := IslandRules.right (rule x k 512 237 12288 5688 no (by decide +kernel)) s22 s97 (by decide)
  have s99 : ink x k 18432 8534=0 := (odd x k 6144 2844).symm.trans s98
  have s100 : ink x k 9216 4267=0 := (even x k 9216 4267).symm.trans s99
  have s101 : ink x k 13824 6401=0 := (odd x k 4608 2133).symm.trans s100
  have s102 : ink x k 20736 9602=0 := (odd x k 6912 3200).symm.trans s101
  have s103 : ink x k 10368 4801=0 := (even x k 10368 4801).symm.trans s102
  have s104 : ink x k 15552 7202=0 := (odd x k 5184 2400).symm.trans s103
  have s105 : ink x k 7776 3601=0 := (even x k 7776 3601).symm.trans s104
  have s106 : ink x k 11664 5402=0 := (odd x k 3888 1800).symm.trans s105
  have s107 : ink x k 23328 10804=0 := (even x k 11664 5402).trans s106
  have s108 : ink x k 46656 21608=0 := (even x k 23328 10804).trans s107
  have s109 : ink x k 31104 14405=0 := (odd x k 15552 7202).trans s108
  have s110 : ink x k 62208 28810=0 := (even x k 31104 14405).trans s109
  have s111 : ink x k 124416 57620=0 := (even x k 62208 28810).trans s110
  have s112 : ink x k 82944 38413=0 := (odd x k 41472 19206).trans s111
  have s113 : ink x k 165888 76826=0 := (even x k 82944 38413).trans s112
  have s114 : ink x k 110592 51217=0 := (odd x k 55296 25608).trans s113
  have s115 : ink x k 4608 2134=1 := (even x k 2304 1067).trans s93
  have s116 : ink x k 9216 4268=1 := (even x k 4608 2134).trans s115
  have s117 : ink x k 18432 8536=1 := (even x k 9216 4268).trans s116
  have s118 : ink x k 36864 17072=1 := (even x k 18432 8536).trans s117
  have s119 : ink x k 24576 11381=1 := (odd x k 12288 5690).trans s118
  have s120 : ink x k 16384 7587=1 := (odd x k 8192 3793).trans s119
  have s121 : ink x k 7776 3604=1 := (even x k 3888 1802).trans s89
  have s122 : ink x k 15552 7208=1 := (even x k 7776 3604).trans s121
  have s123 : ink x k 10368 4805=1 := (odd x k 5184 2402).trans s122
  have s124 : ink x k 6912 3203=1 := (odd x k 3456 1601).trans s123
  have s125 : ink x k 4608 2135=1 := (odd x k 2304 1067).trans s124
  have s126 : ink x k 3072 1423=1 := (odd x k 1536 711).trans s125
  have s127 : ink x k 6144 2846=1 := (even x k 3072 1423).trans s126
  have s128 : ink x k 4096 1897=1 := (odd x k 2048 948).trans s127
  have s129 : ink x k 8192 3794=1 := (even x k 4096 1897).trans s128
  have s130 : ink x k 16384 7588=1 := (even x k 8192 3794).trans s129
  have s131 : ink x k 32768 15175=1 := IslandRules.mid (rule x k 512 237 16384 7587 no (by decide +kernel)) s120 s130
  have s132 : ink x k 49152 22763=1 := (odd x k 16384 7587).symm.trans s131
  have s133 : ink x k 73728 34145=1 := (odd x k 24576 11381).symm.trans s132
  have s134 : ink x k 110592 51218=1 := (odd x k 36864 17072).symm.trans s133
  have s135 : ink x k 55296 25609=1 := (even x k 55296 25609).symm.trans s134
  have s136 : ink x k 55296 25608=0 := IslandRules.left (rule x k 512 237 55296 25608 no (by decide +kernel)) s114 s135 (by decide)
  have s137 : ink x k 27648 12804=0 := (even x k 27648 12804).symm.trans s136
  have s138 : ink x k 13824 6402=0 := (even x k 13824 6402).symm.trans s137
  have s139 : ink x k 9216 4270=1 := (even x k 4608 2135).trans s125
  have s140 : ink x k 18432 8540=1 := (even x k 9216 4270).trans s139
  have s141 : ink x k 12288 5693=1 := (odd x k 6144 2846).trans s140
  have s142 : ink x k 9216 4271=1 := IslandRules.mid (rule x k 512 237 4608 2135 no (by decide +kernel)) s125 s38
  have s143 : ink x k 6144 2847=1 := (odd x k 3072 1423).trans s142
  have s144 : ink x k 12288 5694=1 := (even x k 6144 2847).trans s143
  have s145 : ink x k 24576 11387=1 := IslandRules.mid (rule x k 512 237 12288 5693 no (by decide +kernel)) s141 s144
  have s146 : ink x k 36864 17081=1 := (odd x k 12288 5693).symm.trans s145
  have s147 : ink x k 55296 25622=1 := (odd x k 18432 8540).symm.trans s146
  have s148 : ink x k 27648 12811=1 := (even x k 27648 12811).symm.trans s147
  have s149 : ink x k 41472 19217=1 := (odd x k 13824 6405).symm.trans s148
  have s150 : ink x k 62208 28826=1 := (odd x k 20736 9608).symm.trans s149
  have s151 : ink x k 31104 14413=1 := (even x k 31104 14413).symm.trans s150
  have s152 : ink x k 46656 21620=1 := (odd x k 15552 7206).symm.trans s151
  have s153 : ink x k 23328 10810=1 := (even x k 23328 10810).symm.trans s152
  have s154 : ink x k 11664 5405=1 := (even x k 11664 5405).symm.trans s153
  have s155 : ink x k 17496 8108=1 := (odd x k 5832 2702).symm.trans s154
  have s156 : ink x k 8748 4054=1 := (even x k 8748 4054).symm.trans s155
  have s157 : ink x k 4374 2027=1 := (even x k 4374 2027).symm.trans s156
  have s158 : ink x k 2916 1351=1 := (odd x k 1458 675).trans s157
  have s159 : ink x k 5832 2702=1 := (even x k 2916 1351).trans s158
  have s160 : ink x k 3888 1801=1 := (odd x k 1944 900).trans s159
  have s161 : ink x k 7776 3602=1 := (even x k 3888 1801).trans s160
  have s162 : ink x k 5184 2401=1 := (odd x k 2592 1200).trans s161
  have s163 : ink x k 10368 4802=1 := (even x k 5184 2401).trans s162
  have s164 : ink x k 6912 3201=1 := (odd x k 3456 1600).trans s163
  have s165 : ink x k 13824 6402=1 := (even x k 6912 3201).trans s164
  exact (by decide : 0≠1) (s138.symm.trans s165)
private theorem row512_285 (k : Nat) (h : Island (512*k+285)) : Route (512*k+285) := by
  apply Classical.byContradiction
  intro no
  let x := 512*k+285
  obtain ⟨l,r,m⟩ := IslandTenBase.seed k 512 285 h
  have s1 : ink x k 1536 857=1 := (odd x k 512 285).symm.trans m
  have s2 : ink x k 2304 1286=1 := (odd x k 768 428).symm.trans s1
  have s3 : ink x k 1152 643=1 := (even x k 1152 643).symm.trans s2
  have s4 : ink x k 1728 965=1 := (odd x k 576 321).symm.trans s3
  have s5 : ink x k 2592 1448=1 := (odd x k 864 482).symm.trans s4
  have s6 : ink x k 5184 2896=1 := (even x k 2592 1448).trans s5
  have s7 : ink x k 10368 5792=1 := (even x k 5184 2896).trans s6
  have s8 : ink x k 20736 11584=1 := (even x k 10368 5792).trans s7
  have s9 : ink x k 41472 23168=1 := (even x k 20736 11584).trans s8
  have s10 : ink x k 27648 15445=1 := (odd x k 13824 7722).trans s9
  have s11 : ink x k 55296 30890=1 := (even x k 27648 15445).trans s10
  have s12 : ink x k 36864 20593=1 := (odd x k 18432 10296).trans s11
  have s13 : ink x k 73728 41186=1 := (even x k 36864 20593).trans s12
  have s14 : ink x k 49152 27457=1 := (odd x k 24576 13728).trans s13
  have s16 : ink x k 768 428=0 := (odd x k 256 142).symm.trans l
  have s17 : ink x k 384 214=0 := (even x k 384 214).symm.trans s16
  have s18 : ink x k 192 107=0 := (even x k 192 107).symm.trans s17
  have s19 : ink x k 288 161=0 := (odd x k 96 53).symm.trans s18
  have s20 : ink x k 576 322=0 := (even x k 288 161).trans s19
  have s21 : ink x k 1152 644=0 := (even x k 576 322).trans s20
  have s22 : ink x k 768 429=0 := (odd x k 384 214).trans s21
  have s23 : ink x k 1536 858=0 := (even x k 768 429).trans s22
  have s24 : ink x k 3072 1716=0 := (even x k 1536 858).trans s23
  have s25 : ink x k 6144 3432=0 := (even x k 3072 1716).trans s24
  have s26 : ink x k 12288 6864=0 := (even x k 6144 3432).trans s25
  have s27 : ink x k 24576 13728=0 := (even x k 12288 6864).trans s26
  have s28 : ink x k 24576 13729=1 := IslandRules.right (rule x k 512 285 24576 13728 no (by decide +kernel)) s14 s27 (by decide)
  have s30 : ink x k 1024 572=0 := (even x k 512 286).trans r
  have s31 : ink x k 2048 1144=0 := (even x k 1024 572).trans s30
  have s32 : ink x k 4096 2288=0 := (even x k 2048 1144).trans s31
  have s33 : ink x k 2304 1288=0 := (even x k 1152 644).trans s21
  have s34 : ink x k 4608 2576=0 := (even x k 2304 1288).trans s33
  have s35 : ink x k 3072 1717=0 := (odd x k 1536 858).trans s34
  have s36 : ink x k 6144 3434=0 := (even x k 3072 1717).trans s35
  have s37 : ink x k 4096 2289=0 := (odd x k 2048 1144).trans s36
  have s38 : ink x k 8192 4577=0 := IslandRules.mid (rule x k 512 285 4096 2288 no (by decide +kernel)) s32 s37
  have s39 : ink x k 12288 6866=0 := (odd x k 4096 2288).symm.trans s38
  have s40 : ink x k 6144 3433=0 := (even x k 6144 3433).symm.trans s39
  have s41 : ink x k 12288 6865=0 := IslandRules.mid (rule x k 512 285 6144 3432 no (by decide +kernel)) s25 s40
  have s42 : ink x k 24576 13729=0 := IslandRules.mid (rule x k 512 285 12288 6864 no (by decide +kernel)) s26 s41
  exact (by decide : 1≠0) (s28.symm.trans s42)
private theorem row512_291 (k : Nat) (h : Island (512*k+291)) : Route (512*k+291) := by
  apply Classical.byContradiction
  intro no
  let x := 512*k+291
  obtain ⟨l,r,m⟩ := IslandTenBase.seed k 512 291 h
  have s1 : ink x k 1536 875=1 := (odd x k 512 291).symm.trans m
  have s2 : ink x k 3072 1750=1 := (even x k 1536 875).trans s1
  have s3 : ink x k 6144 3500=1 := (even x k 3072 1750).trans s2
  have s4 : ink x k 12288 7000=1 := (even x k 6144 3500).trans s3
  have s5 : ink x k 24576 14000=1 := (even x k 12288 7000).trans s4
  have s6 : ink x k 49152 28000=1 := (even x k 24576 14000).trans s5
  have s7 : ink x k 2304 1313=1 := (odd x k 768 437).symm.trans s1
  have s8 : ink x k 3456 1970=1 := (odd x k 1152 656).symm.trans s7
  have s9 : ink x k 1728 985=1 := (even x k 1728 985).symm.trans s8
  have s10 : ink x k 2592 1478=1 := (odd x k 864 492).symm.trans s9
  have s11 : ink x k 1296 739=1 := (even x k 1296 739).symm.trans s10
  have s12 : ink x k 1944 1109=1 := (odd x k 648 369).symm.trans s11
  have s13 : ink x k 2916 1664=1 := (odd x k 972 554).symm.trans s12
  have s14 : ink x k 1458 832=1 := (even x k 1458 832).symm.trans s13
  have s15 : ink x k 729 416=1 := (even x k 729 416).symm.trans s14
  have s16 : ink x k 486 277=1 := (odd x k 243 138).trans s15
  have s17 : ink x k 972 554=1 := (even x k 486 277).trans s16
  have s18 : ink x k 1944 1108=1 := (even x k 972 554).trans s17
  have s19 : ink x k 3888 2216=1 := (even x k 1944 1108).trans s18
  have s20 : ink x k 2592 1477=1 := (odd x k 1296 738).trans s19
  have s21 : ink x k 5184 2954=1 := (even x k 2592 1477).trans s20
  have s22 : ink x k 10368 5908=1 := (even x k 5184 2954).trans s21
  have s23 : ink x k 20736 11816=1 := (even x k 10368 5908).trans s22
  have s24 : ink x k 13824 7877=1 := (odd x k 6912 3938).trans s23
  have s25 : ink x k 9216 5251=1 := (odd x k 4608 2625).trans s24
  have s26 : ink x k 18432 10502=1 := (even x k 9216 5251).trans s25
  have s27 : ink x k 12288 7001=1 := (odd x k 6144 3500).trans s26
  have s28 : ink x k 24576 14001=1 := IslandRules.mid (rule x k 512 291 12288 7000 no (by decide +kernel)) s4 s27
  have s29 : ink x k 49152 28001=1 := IslandRules.mid (rule x k 512 291 24576 14000 no (by decide +kernel)) s5 s28
  have s30 : ink x k 98304 56001=1 := IslandRules.mid (rule x k 512 291 49152 28000 no (by decide +kernel)) s6 s29
  have s31 : ink x k 147456 84002=1 := (odd x k 49152 28000).symm.trans s30
  have s33 : ink x k 768 437=0 := (odd x k 256 145).symm.trans l
  have s34 : ink x k 1152 656=0 := (odd x k 384 218).symm.trans s33
  have s35 : ink x k 2304 1312=0 := (even x k 1152 656).trans s34
  have s36 : ink x k 4608 2624=0 := (even x k 2304 1312).trans s35
  have s37 : ink x k 9216 5248=0 := (even x k 4608 2624).trans s36
  have s38 : ink x k 18432 10496=0 := (even x k 9216 5248).trans s37
  have s39 : ink x k 12288 6997=0 := (odd x k 6144 3498).trans s38
  have s40 : ink x k 24576 13994=0 := (even x k 12288 6997).trans s39
  have s41 : ink x k 16384 9329=0 := (odd x k 8192 4664).trans s40
  have s42 : ink x k 2048 1166=1 := (even x k 1024 583).trans m
  have s43 : ink x k 4096 2332=1 := (even x k 2048 1166).trans s42
  have s44 : ink x k 8192 4664=1 := (even x k 4096 2332).trans s43
  have s45 : ink x k 8192 4665=0 := IslandRules.right (rule x k 512 291 8192 4664 no (by decide +kernel)) s41 s44 (by decide)
  have s46 : ink x k 12288 6998=0 := (odd x k 4096 2332).symm.trans s45
  have s47 : ink x k 6144 3499=0 := (even x k 6144 3499).symm.trans s46
  have s48 : ink x k 9216 5249=0 := (odd x k 3072 1749).symm.trans s47
  have s49 : ink x k 13824 7874=0 := (odd x k 4608 2624).symm.trans s48
  have s50 : ink x k 6912 3937=0 := (even x k 6912 3937).symm.trans s49
  have s51 : ink x k 10368 5906=0 := (odd x k 3456 1968).symm.trans s50
  have s52 : ink x k 5184 2953=0 := (even x k 5184 2953).symm.trans s51
  have s53 : ink x k 7776 4430=0 := (odd x k 2592 1476).symm.trans s52
  have s54 : ink x k 15552 8860=0 := (even x k 7776 4430).trans s53
  have s55 : ink x k 31104 17720=0 := (even x k 15552 8860).trans s54
  have s56 : ink x k 20736 11813=0 := (odd x k 10368 5906).trans s55
  have s57 : ink x k 41472 23626=0 := (even x k 20736 11813).trans s56
  have s58 : ink x k 82944 47252=0 := (even x k 41472 23626).trans s57
  have s59 : ink x k 55296 31501=0 := (odd x k 27648 15750).trans s58
  have s60 : ink x k 110592 63002=0 := (even x k 55296 31501).trans s59
  have s61 : ink x k 73728 42001=0 := (odd x k 36864 21000).trans s60
  have s62 : ink x k 147456 84002=0 := (even x k 73728 42001).trans s61
  exact (by decide : 1≠0) (s31.symm.trans s62)
private theorem row512_305 (k : Nat) (h : Island (512*k+305)) : Route (512*k+305) := by
  apply Classical.byContradiction
  intro no
  let x := 512*k+305
  obtain ⟨l,r,m⟩ := IslandTenBase.seed k 512 305 h
  have s1 : ink x k 1536 917=1 := (odd x k 512 305).symm.trans m
  have s2 : ink x k 2304 1376=1 := (odd x k 768 458).symm.trans s1
  have s3 : ink x k 1152 688=1 := (even x k 1152 688).symm.trans s2
  have s5 : ink x k 768 458=0 := (odd x k 256 152).symm.trans l
  have s6 : ink x k 384 229=0 := (even x k 384 229).symm.trans s5
  have s7 : ink x k 576 344=0 := (odd x k 192 114).symm.trans s6
  have s8 : ink x k 1152 688=0 := (even x k 576 344).trans s7
  exact (by decide : 1≠0) (s3.symm.trans s8)
private theorem row512_355 (k : Nat) (h : Island (512*k+355)) : Route (512*k+355) := by
  apply Classical.byContradiction
  intro no
  let x := 512*k+355
  obtain ⟨l,r,m⟩ := IslandTenBase.seed k 512 355 h
  have s1 : ink x k 1536 1067=1 := (odd x k 512 355).symm.trans m
  have s2 : ink x k 2304 1601=1 := (odd x k 768 533).symm.trans s1
  have s3 : ink x k 3456 2402=1 := (odd x k 1152 800).symm.trans s2
  have s4 : ink x k 1728 1201=1 := (even x k 1728 1201).symm.trans s3
  have s5 : ink x k 2592 1802=1 := (odd x k 864 600).symm.trans s4
  have s6 : ink x k 5184 3604=1 := (even x k 2592 1802).trans s5
  have s7 : ink x k 10368 7208=1 := (even x k 5184 3604).trans s6
  have s8 : ink x k 20736 14416=1 := (even x k 10368 7208).trans s7
  have s9 : ink x k 41472 28832=1 := (even x k 20736 14416).trans s8
  have s10 : ink x k 27648 19221=1 := (odd x k 13824 9610).trans s9
  have s11 : ink x k 6912 4805=1 := (odd x k 3456 2402).trans s7
  have s12 : ink x k 4608 3203=1 := (odd x k 2304 1601).trans s11
  have s13 : ink x k 1296 901=1 := (even x k 1296 901).symm.trans s5
  have s14 : ink x k 1944 1352=1 := (odd x k 648 450).symm.trans s13
  have s15 : ink x k 3888 2704=1 := (even x k 1944 1352).trans s14
  have s16 : ink x k 7776 5408=1 := (even x k 3888 2704).trans s15
  have s17 : ink x k 5184 3605=1 := (odd x k 2592 1802).trans s16
  have s18 : ink x k 10368 7210=1 := (even x k 5184 3605).trans s17
  have s19 : ink x k 20736 14420=1 := (even x k 10368 7210).trans s18
  have s20 : ink x k 13824 9613=1 := (odd x k 6912 4806).trans s19
  have s21 : ink x k 27648 19226=1 := (even x k 13824 9613).trans s20
  have s22 : ink x k 18432 12817=1 := (odd x k 9216 6408).trans s21
  have s23 : ink x k 36864 25634=1 := (even x k 18432 12817).trans s22
  have s24 : ink x k 24576 17089=1 := (odd x k 12288 8544).trans s23
  have s25 : ink x k 49152 34178=1 := (even x k 24576 17089).trans s24
  have s26 : ink x k 32768 22785=1 := (odd x k 16384 11392).trans s25
  have s28 : ink x k 1024 712=0 := (even x k 512 356).trans r
  have s29 : ink x k 2048 1424=0 := (even x k 1024 712).trans s28
  have s30 : ink x k 4096 2848=0 := (even x k 2048 1424).trans s29
  have s31 : ink x k 8192 5696=0 := (even x k 4096 2848).trans s30
  have s32 : ink x k 16384 11392=0 := (even x k 8192 5696).trans s31
  have s33 : ink x k 16384 11393=1 := IslandRules.right (rule x k 512 355 16384 11392 no (by decide +kernel)) s26 s32 (by decide)
  have s34 : ink x k 8192 5697=1 := IslandRules.right (rule x k 512 355 8192 5696 no (by decide +kernel)) s33 s31 (by decide)
  have s35 : ink x k 12288 8546=1 := (odd x k 4096 2848).symm.trans s34
  have s36 : ink x k 6144 4273=1 := (even x k 6144 4273).symm.trans s35
  have s37 : ink x k 9216 6410=1 := (odd x k 3072 2136).symm.trans s36
  have s38 : ink x k 4608 3205=1 := (even x k 4608 3205).symm.trans s37
  have s39 : ink x k 6912 4808=1 := (odd x k 2304 1602).symm.trans s38
  have s40 : ink x k 3456 2404=1 := (even x k 3456 2404).symm.trans s39
  have s41 : ink x k 1728 1202=1 := (even x k 1728 1202).symm.trans s40
  have s42 : ink x k 1152 801=1 := (odd x k 576 400).trans s41
  have s43 : ink x k 2304 1602=1 := (even x k 1152 801).trans s42
  have s44 : ink x k 4608 3204=1 := (even x k 2304 1602).trans s43
  have s45 : ink x k 9216 6407=1 := IslandRules.mid (rule x k 512 355 4608 3203 no (by decide +kernel)) s12 s44
  have s46 : ink x k 13824 9611=1 := (odd x k 4608 3203).symm.trans s45
  have s47 : ink x k 27648 19222=1 := (even x k 13824 9611).trans s46
  have s48 : ink x k 55296 38443=1 := IslandRules.mid (rule x k 512 355 27648 19221 no (by decide +kernel)) s10 s47
  have s49 : ink x k 82944 57665=1 := (odd x k 27648 19221).symm.trans s48
  have s50 : ink x k 124416 86498=1 := (odd x k 41472 28832).symm.trans s49
  have s51 : ink x k 62208 43249=1 := (even x k 62208 43249).symm.trans s50
  have s52 : ink x k 93312 64874=1 := (odd x k 31104 21624).symm.trans s51
  have s53 : ink x k 46656 32437=1 := (even x k 46656 32437).symm.trans s52
  have s54 : ink x k 69984 48656=1 := (odd x k 23328 16218).symm.trans s53
  have s55 : ink x k 34992 24328=1 := (even x k 34992 24328).symm.trans s54
  have s56 : ink x k 17496 12164=1 := (even x k 17496 12164).symm.trans s55
  have s58 : ink x k 768 533=0 := (odd x k 256 177).symm.trans l
  have s59 : ink x k 1152 800=0 := (odd x k 384 266).symm.trans s58
  have s60 : ink x k 2304 1600=0 := (even x k 1152 800).trans s59
  have s61 : ink x k 4608 3200=0 := (even x k 2304 1600).trans s60
  have s62 : ink x k 9216 6400=0 := (even x k 4608 3200).trans s61
  have s63 : ink x k 18432 12800=0 := (even x k 9216 6400).trans s62
  have s64 : ink x k 12288 8533=0 := (odd x k 6144 4266).trans s63
  have s65 : ink x k 24576 17066=0 := (even x k 12288 8533).trans s64
  have s66 : ink x k 16384 11377=0 := (odd x k 8192 5688).trans s65
  have s67 : ink x k 2048 1422=1 := (even x k 1024 711).trans m
  have s68 : ink x k 4096 2844=1 := (even x k 2048 1422).trans s67
  have s69 : ink x k 8192 5688=1 := (even x k 4096 2844).trans s68
  have s70 : ink x k 8192 5689=0 := IslandRules.right (rule x k 512 355 8192 5688 no (by decide +kernel)) s66 s69 (by decide)
  have s71 : ink x k 12288 8534=0 := (odd x k 4096 2844).symm.trans s70
  have s72 : ink x k 6144 4267=0 := (even x k 6144 4267).symm.trans s71
  have s73 : ink x k 9216 6401=0 := (odd x k 3072 2133).symm.trans s72
  have s74 : ink x k 13824 9602=0 := (odd x k 4608 3200).symm.trans s73
  have s75 : ink x k 6912 4801=0 := (even x k 6912 4801).symm.trans s74
  have s76 : ink x k 10368 7202=0 := (odd x k 3456 2400).symm.trans s75
  have s77 : ink x k 5184 3601=0 := (even x k 5184 3601).symm.trans s76
  have s78 : ink x k 7776 5402=0 := (odd x k 2592 1800).symm.trans s77
  have s79 : ink x k 15552 10804=0 := (even x k 7776 5402).trans s78
  have s80 : ink x k 31104 21608=0 := (even x k 15552 10804).trans s79
  have s81 : ink x k 20736 14405=0 := (odd x k 10368 7202).trans s80
  have s82 : ink x k 41472 28810=0 := (even x k 20736 14405).trans s81
  have s83 : ink x k 82944 57620=0 := (even x k 41472 28810).trans s82
  have s84 : ink x k 55296 38413=0 := (odd x k 27648 19206).trans s83
  have s85 : ink x k 110592 76826=0 := (even x k 55296 38413).trans s84
  have s86 : ink x k 73728 51217=0 := (odd x k 36864 25608).trans s85
  have s87 : ink x k 147456 102434=0 := (even x k 73728 51217).trans s86
  have s88 : ink x k 98304 68289=0 := (odd x k 49152 34144).trans s87
  have s89 : ink x k 3072 2134=1 := (even x k 1536 1067).trans s1
  have s90 : ink x k 6144 4268=1 := (even x k 3072 2134).trans s89
  have s91 : ink x k 12288 8536=1 := (even x k 6144 4268).trans s90
  have s92 : ink x k 24576 17072=1 := (even x k 12288 8536).trans s91
  have s93 : ink x k 49152 34144=1 := (even x k 24576 17072).trans s92
  have s94 : ink x k 49152 34145=0 := IslandRules.right (rule x k 512 355 49152 34144 no (by decide +kernel)) s88 s93 (by decide)
  have s95 : ink x k 24576 17073=0 := IslandRules.right (rule x k 512 355 24576 17072 no (by decide +kernel)) s94 s92 (by decide)
  have s96 : ink x k 36864 25610=0 := (odd x k 12288 8536).symm.trans s95
  have s97 : ink x k 18432 12805=0 := (even x k 18432 12805).symm.trans s96
  have s98 : ink x k 27648 19208=0 := (odd x k 9216 6402).symm.trans s97
  have s99 : ink x k 13824 9604=0 := (even x k 13824 9604).symm.trans s98
  have s100 : ink x k 6912 4802=0 := (even x k 6912 4802).symm.trans s99
  have s101 : ink x k 3456 2401=0 := (even x k 3456 2401).symm.trans s100
  have s102 : ink x k 5184 3602=0 := (odd x k 1728 1200).symm.trans s101
  have s103 : ink x k 2592 1801=0 := (even x k 2592 1801).symm.trans s102
  have s104 : ink x k 3888 2702=0 := (odd x k 1296 900).symm.trans s103
  have s105 : ink x k 1944 1351=0 := (even x k 1944 1351).symm.trans s104
  have s106 : ink x k 2916 2027=0 := (odd x k 972 675).symm.trans s105
  have s107 : ink x k 4374 3041=0 := (odd x k 1458 1013).symm.trans s106
  have s108 : ink x k 8748 6082=0 := (even x k 4374 3041).trans s107
  have s109 : ink x k 17496 12164=0 := (even x k 8748 6082).trans s108
  exact (by decide : 1≠0) (s56.symm.trans s109)
private theorem row512_368 (k : Nat) (h : Island (512*k+368)) : Route (512*k+368) := by
  apply Classical.byContradiction
  intro no
  let x := 512*k+368
  obtain ⟨l,r,m⟩ := IslandTenBase.seed k 512 368 h
  have s1 : ink x k 768 554=0 := (odd x k 256 184).symm.trans r
  have s2 : ink x k 384 277=0 := (even x k 384 277).symm.trans s1
  have s3 : ink x k 576 416=0 := (odd x k 192 138).symm.trans s2
  have s4 : ink x k 1152 832=0 := (even x k 576 416).trans s3
  have s5 : ink x k 2304 1664=0 := (even x k 1152 832).trans s4
  have s6 : ink x k 4608 3328=0 := (even x k 2304 1664).trans s5
  have s7 : ink x k 9216 6656=0 := (even x k 4608 3328).trans s6
  have s8 : ink x k 18432 13312=0 := (even x k 9216 6656).trans s7
  have s9 : ink x k 36864 26624=0 := (even x k 18432 13312).trans s8
  have s10 : ink x k 24576 17749=0 := (odd x k 12288 8874).trans s9
  have s11 : ink x k 49152 35498=0 := (even x k 24576 17749).trans s10
  have s12 : ink x k 32768 23665=0 := (odd x k 16384 11832).trans s11
  have s14 : ink x k 1536 1106=1 := (odd x k 512 368).symm.trans m
  have s15 : ink x k 768 553=1 := (even x k 768 553).symm.trans s14
  have s16 : ink x k 1152 830=1 := (odd x k 384 276).symm.trans s15
  have s17 : ink x k 576 415=1 := (even x k 576 415).symm.trans s16
  have s18 : ink x k 864 623=1 := (odd x k 288 207).symm.trans s17
  have s19 : ink x k 1296 935=1 := (odd x k 432 311).symm.trans s18
  have s20 : ink x k 2592 1870=1 := (even x k 1296 935).trans s19
  have s21 : ink x k 5184 3740=1 := (even x k 2592 1870).trans s20
  have s22 : ink x k 10368 7480=1 := (even x k 5184 3740).trans s21
  have s23 : ink x k 20736 14960=1 := (even x k 10368 7480).trans s22
  have s24 : ink x k 13824 9973=1 := (odd x k 6912 4986).trans s23
  have s25 : ink x k 27648 19946=1 := (even x k 13824 9973).trans s24
  have s26 : ink x k 18432 13297=1 := (odd x k 9216 6648).trans s25
  have s27 : ink x k 36864 26594=1 := (even x k 18432 13297).trans s26
  have s28 : ink x k 24576 17729=1 := (odd x k 12288 8864).trans s27
  have s29 : ink x k 1536 1108=0 := (even x k 768 554).trans s1
  have s30 : ink x k 3072 2216=0 := (even x k 1536 1108).trans s29
  have s31 : ink x k 6144 4432=0 := (even x k 3072 2216).trans s30
  have s32 : ink x k 12288 8864=0 := (even x k 6144 4432).trans s31
  have s33 : ink x k 12288 8865=1 := IslandRules.right (rule x k 512 368 12288 8864 no (by decide +kernel)) s28 s32 (by decide)
  have s34 : ink x k 6144 4433=1 := IslandRules.right (rule x k 512 368 6144 4432 no (by decide +kernel)) s33 s31 (by decide)
  have s35 : ink x k 3072 2217=1 := IslandRules.right (rule x k 512 368 3072 2216 no (by decide +kernel)) s34 s30 (by decide)
  have s36 : ink x k 4608 3326=1 := (odd x k 1536 1108).symm.trans s35
  have s37 : ink x k 2304 1663=1 := (even x k 2304 1663).symm.trans s36
  have s38 : ink x k 3456 2495=1 := (odd x k 1152 831).symm.trans s37
  have s39 : ink x k 5184 3743=1 := (odd x k 1728 1247).symm.trans s38
  have s40 : ink x k 10368 7486=1 := (even x k 5184 3743).trans s39
  have s41 : ink x k 20736 14972=1 := (even x k 10368 7486).trans s40
  have s42 : ink x k 41472 29944=1 := (even x k 20736 14972).trans s41
  have s43 : ink x k 82944 59888=1 := (even x k 41472 29944).trans s42
  have s44 : ink x k 55296 39925=1 := (odd x k 27648 19962).trans s43
  have s45 : ink x k 110592 79850=1 := (even x k 55296 39925).trans s44
  have s46 : ink x k 73728 53233=1 := (odd x k 36864 26616).trans s45
  have s47 : ink x k 147456 106466=1 := (even x k 73728 53233).trans s46
  have s48 : ink x k 98304 70977=1 := (odd x k 49152 35488).trans s47
  have s49 : ink x k 1536 1109=0 := (odd x k 768 554).trans s5
  have s50 : ink x k 3072 2218=0 := (even x k 1536 1109).trans s49
  have s51 : ink x k 6144 4436=0 := (even x k 3072 2218).trans s50
  have s52 : ink x k 12288 8872=0 := (even x k 6144 4436).trans s51
  have s53 : ink x k 24576 17744=0 := (even x k 12288 8872).trans s52
  have s54 : ink x k 49152 35488=0 := (even x k 24576 17744).trans s53
  have s55 : ink x k 49152 35489=1 := IslandRules.right (rule x k 512 368 49152 35488 no (by decide +kernel)) s48 s54 (by decide)
  have s56 : ink x k 24576 17745=1 := IslandRules.right (rule x k 512 368 24576 17744 no (by decide +kernel)) s55 s53 (by decide)
  have s57 : ink x k 12288 8873=1 := IslandRules.right (rule x k 512 368 12288 8872 no (by decide +kernel)) s56 s52 (by decide)
  have s58 : ink x k 8192 5915=1 := (odd x k 4096 2957).trans s57
  have s59 : ink x k 4096 2957=0 := (odd x k 2048 1478).trans s51
  have s60 : ink x k 4096 2958=1 := IslandRules.right (rule x k 512 368 4096 2957 no (by decide +kernel)) s58 s59 (by decide)
  have s61 : ink x k 8192 5916=1 := (even x k 4096 2958).trans s60
  have s62 : ink x k 16384 11832=1 := (even x k 8192 5916).trans s61
  have s63 : ink x k 16384 11833=0 := IslandRules.right (rule x k 512 368 16384 11832 no (by decide +kernel)) s12 s62 (by decide)
  have s64 : ink x k 24576 17750=0 := (odd x k 8192 5916).symm.trans s63
  have s65 : ink x k 12288 8875=0 := (even x k 12288 8875).symm.trans s64
  have s66 : ink x k 18432 13313=0 := (odd x k 6144 4437).symm.trans s65
  have s67 : ink x k 27648 19970=0 := (odd x k 9216 6656).symm.trans s66
  have s68 : ink x k 13824 9985=0 := (even x k 13824 9985).symm.trans s67
  have s69 : ink x k 20736 14978=0 := (odd x k 6912 4992).symm.trans s68
  have s70 : ink x k 10368 7489=0 := (even x k 10368 7489).symm.trans s69
  have s71 : ink x k 15552 11234=0 := (odd x k 5184 3744).symm.trans s70
  have s72 : ink x k 7776 5617=0 := (even x k 7776 5617).symm.trans s71
  have s73 : ink x k 11664 8426=0 := (odd x k 3888 2808).symm.trans s72
  have s74 : ink x k 5832 4213=0 := (even x k 5832 4213).symm.trans s73
  have s75 : ink x k 8748 6320=0 := (odd x k 2916 2106).symm.trans s74
  have s76 : ink x k 17496 12640=0 := (even x k 8748 6320).trans s75
  have s77 : ink x k 34992 25280=0 := (even x k 17496 12640).trans s76
  have s78 : ink x k 23328 16853=0 := (odd x k 11664 8426).trans s77
  have s79 : ink x k 46656 33706=0 := (even x k 23328 16853).trans s78
  have s80 : ink x k 93312 67412=0 := (even x k 46656 33706).trans s79
  have s81 : ink x k 62208 44941=0 := (odd x k 31104 22470).trans s80
  have s82 : ink x k 124416 89882=0 := (even x k 62208 44941).trans s81
  have s83 : ink x k 82944 59921=0 := (odd x k 41472 29960).trans s82
  have s84 : ink x k 2048 1479=1 := (even x k 2048 1479).symm.trans s60
  have s85 : ink x k 3072 2219=1 := (odd x k 1024 739).symm.trans s84
  have s86 : ink x k 1536 1110=1 := IslandRules.right (rule x k 512 368 1536 1109 no (by decide +kernel)) s85 s49 (by decide)
  have s87 : ink x k 3072 2220=1 := (even x k 1536 1110).trans s86
  have s88 : ink x k 6144 4439=1 := IslandRules.mid (rule x k 512 368 3072 2219 no (by decide +kernel)) s85 s87
  have s89 : ink x k 6144 4440=1 := (even x k 3072 2220).trans s87
  have s90 : ink x k 12288 8879=1 := IslandRules.mid (rule x k 512 368 6144 4439 no (by decide +kernel)) s88 s89
  have s91 : ink x k 18432 13319=1 := (odd x k 6144 4439).symm.trans s90
  have s92 : ink x k 27648 19979=1 := (odd x k 9216 6659).symm.trans s91
  have s93 : ink x k 41472 29969=1 := (odd x k 13824 9989).symm.trans s92
  have s94 : ink x k 62208 44954=1 := (odd x k 20736 14984).symm.trans s93
  have s95 : ink x k 31104 22477=1 := (even x k 31104 22477).symm.trans s94
  have s96 : ink x k 46656 33716=1 := (odd x k 15552 11238).symm.trans s95
  have s97 : ink x k 23328 16858=1 := (even x k 23328 16858).symm.trans s96
  have s98 : ink x k 11664 8429=1 := (even x k 11664 8429).symm.trans s97
  have s99 : ink x k 17496 12644=1 := (odd x k 5832 4214).symm.trans s98
  have s100 : ink x k 8748 6322=1 := (even x k 8748 6322).symm.trans s99
  have s101 : ink x k 4374 3161=1 := (even x k 4374 3161).symm.trans s100
  have s102 : ink x k 2916 2107=1 := (odd x k 1458 1053).trans s101
  have s103 : ink x k 5832 4214=1 := (even x k 2916 2107).trans s102
  have s104 : ink x k 3888 2809=1 := (odd x k 1944 1404).trans s103
  have s105 : ink x k 7776 5618=1 := (even x k 3888 2809).trans s104
  have s106 : ink x k 5184 3745=1 := (odd x k 2592 1872).trans s105
  have s107 : ink x k 10368 7490=1 := (even x k 5184 3745).trans s106
  have s108 : ink x k 20736 14980=1 := (even x k 10368 7490).trans s107
  have s109 : ink x k 41472 29960=1 := (even x k 20736 14980).trans s108
  have s110 : ink x k 1024 739=0 := (odd x k 512 369).trans s49
  have s111 : ink x k 1024 740=1 := IslandRules.right (rule x k 512 368 1024 739 no (by decide +kernel)) s84 s110 (by decide)
  have s112 : ink x k 2048 1480=1 := (even x k 1024 740).trans s111
  have s113 : ink x k 4096 2959=1 := IslandRules.mid (rule x k 512 368 2048 1479 no (by decide +kernel)) s84 s112
  have s114 : ink x k 8192 5918=1 := (even x k 4096 2959).trans s113
  have s115 : ink x k 16384 11836=1 := (even x k 8192 5918).trans s114
  have s116 : ink x k 32768 23672=1 := (even x k 16384 11836).trans s115
  have s117 : ink x k 65536 47344=1 := (even x k 32768 23672).trans s116
  have s118 : ink x k 4608 3329=1 := (odd x k 1536 1109).symm.trans s85
  have s119 : ink x k 9216 6658=1 := (even x k 4608 3329).trans s118
  have s120 : ink x k 18432 13316=1 := (even x k 9216 6658).trans s119
  have s121 : ink x k 36864 26632=1 := (even x k 18432 13316).trans s120
  have s122 : ink x k 73728 53264=1 := (even x k 36864 26632).trans s121
  have s123 : ink x k 49152 35509=1 := (odd x k 24576 17754).trans s122
  have s124 : ink x k 98304 71018=1 := (even x k 49152 35509).trans s123
  have s125 : ink x k 65536 47345=1 := (odd x k 32768 23672).trans s124
  have s126 : ink x k 131072 94689=1 := IslandRules.mid (rule x k 512 368 65536 47344 no (by decide +kernel)) s117 s125
  have s127 : ink x k 196608 142034=1 := (odd x k 65536 47344).symm.trans s126
  have s128 : ink x k 98304 71017=1 := (even x k 98304 71017).symm.trans s127
  have s129 : ink x k 147456 106526=1 := (odd x k 49152 35508).symm.trans s128
  have s130 : ink x k 73728 53263=1 := (even x k 73728 53263).symm.trans s129
  have s131 : ink x k 110592 79895=1 := (odd x k 36864 26631).symm.trans s130
  have s132 : ink x k 165888 119843=1 := (odd x k 55296 39947).symm.trans s131
  have s133 : ink x k 82944 59922=1 := IslandRules.right (rule x k 512 368 82944 59921 no (by decide +kernel)) s132 s83 (by decide)
  have s134 : ink x k 41472 29961=1 := (even x k 41472 29961).symm.trans s133
  have s135 : ink x k 82944 59921=1 := IslandRules.mid (rule x k 512 368 41472 29960 no (by decide +kernel)) s109 s134
  exact (by decide : 0≠1) (s83.symm.trans s135)
private theorem row512_401 (k : Nat) (h : Island (512*k+401)) : Route (512*k+401) := by
  apply Classical.byContradiction
  intro no
  let x := 512*k+401
  obtain ⟨l,r,m⟩ := IslandTenBase.seed k 512 401 h
  have s1 : ink x k 1536 1205=1 := (odd x k 512 401).symm.trans m
  have s2 : ink x k 2304 1808=1 := (odd x k 768 602).symm.trans s1
  have s3 : ink x k 1152 904=1 := (even x k 1152 904).symm.trans s2
  have s5 : ink x k 768 602=0 := (odd x k 256 200).symm.trans l
  have s6 : ink x k 384 301=0 := (even x k 384 301).symm.trans s5
  have s7 : ink x k 576 452=0 := (odd x k 192 150).symm.trans s6
  have s8 : ink x k 1152 904=0 := (even x k 576 452).trans s7
  exact (by decide : 1≠0) (s3.symm.trans s8)
private theorem row512_413 (k : Nat) (h : Island (512*k+413)) : Route (512*k+413) := by
  apply Classical.byContradiction
  intro no
  let x := 512*k+413
  obtain ⟨l,r,m⟩ := IslandTenBase.seed k 512 413 h
  have s1 : ink x k 1536 1241=1 := (odd x k 512 413).symm.trans m
  have s2 : ink x k 2304 1862=1 := (odd x k 768 620).symm.trans s1
  have s3 : ink x k 1152 931=1 := (even x k 1152 931).symm.trans s2
  have s4 : ink x k 1728 1397=1 := (odd x k 576 465).symm.trans s3
  have s5 : ink x k 2592 2096=1 := (odd x k 864 698).symm.trans s4
  have s6 : ink x k 5184 4192=1 := (even x k 2592 2096).trans s5
  have s7 : ink x k 10368 8384=1 := (even x k 5184 4192).trans s6
  have s8 : ink x k 20736 16768=1 := (even x k 10368 8384).trans s7
  have s9 : ink x k 41472 33536=1 := (even x k 20736 16768).trans s8
  have s10 : ink x k 27648 22357=1 := (odd x k 13824 11178).trans s9
  have s11 : ink x k 55296 44714=1 := (even x k 27648 22357).trans s10
  have s12 : ink x k 36864 29809=1 := (odd x k 18432 14904).trans s11
  have s13 : ink x k 73728 59618=1 := (even x k 36864 29809).trans s12
  have s14 : ink x k 49152 39745=1 := (odd x k 24576 19872).trans s13
  have s16 : ink x k 768 620=0 := (odd x k 256 206).symm.trans l
  have s17 : ink x k 384 310=0 := (even x k 384 310).symm.trans s16
  have s18 : ink x k 192 155=0 := (even x k 192 155).symm.trans s17
  have s19 : ink x k 288 233=0 := (odd x k 96 77).symm.trans s18
  have s20 : ink x k 576 466=0 := (even x k 288 233).trans s19
  have s21 : ink x k 1152 932=0 := (even x k 576 466).trans s20
  have s22 : ink x k 768 621=0 := (odd x k 384 310).trans s21
  have s23 : ink x k 1536 1242=0 := (even x k 768 621).trans s22
  have s24 : ink x k 3072 2484=0 := (even x k 1536 1242).trans s23
  have s25 : ink x k 6144 4968=0 := (even x k 3072 2484).trans s24
  have s26 : ink x k 12288 9936=0 := (even x k 6144 4968).trans s25
  have s27 : ink x k 24576 19872=0 := (even x k 12288 9936).trans s26
  have s28 : ink x k 24576 19873=1 := IslandRules.right (rule x k 512 413 24576 19872 no (by decide +kernel)) s14 s27 (by decide)
  have s30 : ink x k 1024 828=0 := (even x k 512 414).trans r
  have s31 : ink x k 2048 1656=0 := (even x k 1024 828).trans s30
  have s32 : ink x k 4096 3312=0 := (even x k 2048 1656).trans s31
  have s33 : ink x k 2304 1864=0 := (even x k 1152 932).trans s21
  have s34 : ink x k 4608 3728=0 := (even x k 2304 1864).trans s33
  have s35 : ink x k 3072 2485=0 := (odd x k 1536 1242).trans s34
  have s36 : ink x k 6144 4970=0 := (even x k 3072 2485).trans s35
  have s37 : ink x k 4096 3313=0 := (odd x k 2048 1656).trans s36
  have s38 : ink x k 8192 6625=0 := IslandRules.mid (rule x k 512 413 4096 3312 no (by decide +kernel)) s32 s37
  have s39 : ink x k 12288 9938=0 := (odd x k 4096 3312).symm.trans s38
  have s40 : ink x k 6144 4969=0 := (even x k 6144 4969).symm.trans s39
  have s41 : ink x k 12288 9937=0 := IslandRules.mid (rule x k 512 413 6144 4968 no (by decide +kernel)) s25 s40
  have s42 : ink x k 24576 19873=0 := IslandRules.mid (rule x k 512 413 12288 9936 no (by decide +kernel)) s26 s41
  exact (by decide : 1≠0) (s28.symm.trans s42)
private theorem row512_429 (k : Nat) (h : Island (512*k+429)) : Route (512*k+429) := by
  apply Classical.byContradiction
  intro no
  let x := 512*k+429
  obtain ⟨l,r,m⟩ := IslandTenBase.seed k 512 429 h
  have s1 : ink x k 256 215=0 := (even x k 256 215).symm.trans r
  have s2 : ink x k 384 323=0 := (odd x k 128 107).symm.trans s1
  have s3 : ink x k 576 485=0 := (odd x k 192 161).symm.trans s2
  have s4 : ink x k 1152 970=0 := (even x k 576 485).trans s3
  have s5 : ink x k 2304 1940=0 := (even x k 1152 970).trans s4
  have s6 : ink x k 4608 3880=0 := (even x k 2304 1940).trans s5
  have s7 : ink x k 9216 7760=0 := (even x k 4608 3880).trans s6
  have s8 : ink x k 6144 5173=0 := (odd x k 3072 2586).trans s7
  have s9 : ink x k 12288 10346=0 := (even x k 6144 5173).trans s8
  have s10 : ink x k 8192 6897=0 := (odd x k 4096 3448).trans s9
  have s12 : ink x k 1536 1289=1 := (odd x k 512 429).symm.trans m
  have s13 : ink x k 2304 1934=1 := (odd x k 768 644).symm.trans s12
  have s14 : ink x k 1152 967=1 := (even x k 1152 967).symm.trans s13
  have s15 : ink x k 1728 1451=1 := (odd x k 576 483).symm.trans s14
  have s16 : ink x k 2592 2177=1 := (odd x k 864 725).symm.trans s15
  have s17 : ink x k 3888 3266=1 := (odd x k 1296 1088).symm.trans s16
  have s18 : ink x k 1944 1633=1 := (even x k 1944 1633).symm.trans s17
  have s19 : ink x k 2916 2450=1 := (odd x k 972 816).symm.trans s18
  have s20 : ink x k 1458 1225=1 := (even x k 1458 1225).symm.trans s19
  have s21 : ink x k 2187 1838=1 := (odd x k 729 612).symm.trans s20
  have s22 : ink x k 4374 3676=1 := (even x k 2187 1838).trans s21
  have s23 : ink x k 8748 7352=1 := (even x k 4374 3676).trans s22
  have s24 : ink x k 5832 4901=1 := (odd x k 2916 2450).trans s23
  have s25 : ink x k 11664 9802=1 := (even x k 5832 4901).trans s24
  have s26 : ink x k 23328 19604=1 := (even x k 11664 9802).trans s25
  have s27 : ink x k 15552 13069=1 := (odd x k 7776 6534).trans s26
  have s28 : ink x k 31104 26138=1 := (even x k 15552 13069).trans s27
  have s29 : ink x k 20736 17425=1 := (odd x k 10368 8712).trans s28
  have s30 : ink x k 41472 34850=1 := (even x k 20736 17425).trans s29
  have s31 : ink x k 27648 23233=1 := (odd x k 13824 11616).trans s30
  have s32 : ink x k 55296 46466=1 := (even x k 27648 23233).trans s31
  have s33 : ink x k 36864 30977=1 := (odd x k 18432 15488).trans s32
  have s35 : ink x k 768 644=0 := (odd x k 256 214).symm.trans l
  have s36 : ink x k 384 322=0 := (even x k 384 322).symm.trans s35
  have s37 : ink x k 192 161=0 := (even x k 192 161).symm.trans s36
  have s38 : ink x k 288 242=0 := (odd x k 96 80).symm.trans s37
  have s39 : ink x k 576 484=0 := (even x k 288 242).trans s38
  have s40 : ink x k 1152 968=0 := (even x k 576 484).trans s39
  have s41 : ink x k 2304 1936=0 := (even x k 1152 968).trans s40
  have s42 : ink x k 4608 3872=0 := (even x k 2304 1936).trans s41
  have s43 : ink x k 9216 7744=0 := (even x k 4608 3872).trans s42
  have s44 : ink x k 18432 15488=0 := (even x k 9216 7744).trans s43
  have s45 : ink x k 18432 15489=1 := IslandRules.right (rule x k 512 429 18432 15488 no (by decide +kernel)) s33 s44 (by decide)
  have s46 : ink x k 9216 7745=1 := IslandRules.right (rule x k 512 429 9216 7744 no (by decide +kernel)) s45 s43 (by decide)
  have s47 : ink x k 6144 5163=1 := (odd x k 3072 2581).trans s46
  have s48 : ink x k 3072 2581=0 := (odd x k 1536 1290).trans s42
  have s49 : ink x k 3072 2582=1 := IslandRules.right (rule x k 512 429 3072 2581 no (by decide +kernel)) s47 s48 (by decide)
  have s50 : ink x k 1536 1291=1 := (even x k 1536 1291).symm.trans s49
  have s51 : ink x k 2304 1937=1 := (odd x k 768 645).symm.trans s50
  have s52 : ink x k 3456 2906=1 := (odd x k 1152 968).symm.trans s51
  have s53 : ink x k 1728 1453=1 := (even x k 1728 1453).symm.trans s52
  have s54 : ink x k 2592 2180=1 := (odd x k 864 726).symm.trans s53
  have s55 : ink x k 1296 1090=1 := (even x k 1296 1090).symm.trans s54
  have s56 : ink x k 648 545=1 := (even x k 648 545).symm.trans s55
  have s57 : ink x k 972 818=1 := (odd x k 324 272).symm.trans s56
  have s58 : ink x k 486 409=1 := (even x k 486 409).symm.trans s57
  have s59 : ink x k 729 614=1 := (odd x k 243 204).symm.trans s58
  have s60 : ink x k 1458 1228=1 := (even x k 729 614).trans s59
  have s61 : ink x k 2916 2456=1 := (even x k 1458 1228).trans s60
  have s62 : ink x k 1944 1637=1 := (odd x k 972 818).trans s61
  have s63 : ink x k 1296 1091=1 := (odd x k 648 545).trans s62
  have s64 : ink x k 2592 2182=1 := (even x k 1296 1091).trans s63
  have s65 : ink x k 5184 4364=1 := (even x k 2592 2182).trans s64
  have s66 : ink x k 3456 2909=1 := (odd x k 1728 1454).trans s65
  have s67 : ink x k 2304 1939=1 := (odd x k 1152 969).trans s66
  have s68 : ink x k 4608 3878=1 := (even x k 2304 1939).trans s67
  have s69 : ink x k 3072 2585=1 := (odd x k 1536 1292).trans s68
  have s70 : ink x k 2048 1723=1 := (odd x k 1024 861).trans s69
  have s71 : ink x k 768 646=0 := (even x k 384 323).trans s2
  have s72 : ink x k 1536 1292=0 := (even x k 768 646).trans s71
  have s73 : ink x k 1024 861=0 := (odd x k 512 430).trans s72
  have s74 : ink x k 1024 862=1 := IslandRules.right (rule x k 512 429 1024 861 no (by decide +kernel)) s70 s73 (by decide)
  have s75 : ink x k 2048 1724=1 := (even x k 1024 862).trans s74
  have s76 : ink x k 4096 3448=1 := (even x k 2048 1724).trans s75
  have s77 : ink x k 4096 3449=0 := IslandRules.right (rule x k 512 429 4096 3448 no (by decide +kernel)) s10 s76 (by decide)
  have s78 : ink x k 3888 3274=1 := (even x k 1944 1637).trans s62
  have s79 : ink x k 7776 6548=1 := (even x k 3888 3274).trans s78
  have s80 : ink x k 15552 13096=1 := (even x k 7776 6548).trans s79
  have s81 : ink x k 31104 26192=1 := (even x k 15552 13096).trans s80
  have s82 : ink x k 20736 17461=1 := (odd x k 10368 8730).trans s81
  have s83 : ink x k 41472 34922=1 := (even x k 20736 17461).trans s82
  have s84 : ink x k 27648 23281=1 := (odd x k 13824 11640).trans s83
  have s85 : ink x k 55296 46562=1 := (even x k 27648 23281).trans s84
  have s86 : ink x k 36864 31041=1 := (odd x k 18432 15520).trans s85
  have s87 : ink x k 18432 15520=0 := (even x k 9216 7760).trans s7
  have s88 : ink x k 18432 15521=1 := IslandRules.right (rule x k 512 429 18432 15520 no (by decide +kernel)) s86 s87 (by decide)
  have s89 : ink x k 12288 10347=1 := (odd x k 6144 5173).trans s88
  have s90 : ink x k 6144 5174=1 := IslandRules.right (rule x k 512 429 6144 5173 no (by decide +kernel)) s89 s8 (by decide)
  have s91 : ink x k 4096 3449=1 := (odd x k 2048 1724).trans s90
  exact (by decide : 0≠1) (s77.symm.trans s91)
private theorem row512_433 (k : Nat) (h : Island (512*k+433)) : Route (512*k+433) := by
  apply Classical.byContradiction
  intro no
  let x := 512*k+433
  obtain ⟨l,r,m⟩ := IslandTenBase.seed k 512 433 h
  have s1 : ink x k 1536 1301=1 := (odd x k 512 433).symm.trans m
  have s2 : ink x k 2304 1952=1 := (odd x k 768 650).symm.trans s1
  have s3 : ink x k 1152 976=1 := (even x k 1152 976).symm.trans s2
  have s5 : ink x k 768 650=0 := (odd x k 256 216).symm.trans l
  have s6 : ink x k 384 325=0 := (even x k 384 325).symm.trans s5
  have s7 : ink x k 576 488=0 := (odd x k 192 162).symm.trans s6
  have s8 : ink x k 1152 976=0 := (even x k 576 488).trans s7
  exact (by decide : 1≠0) (s3.symm.trans s8)
private theorem row512_445 (k : Nat) (h : Island (512*k+445)) : Route (512*k+445) := by
  apply Classical.byContradiction
  intro no
  let x := 512*k+445
  obtain ⟨l,r,m⟩ := IslandTenBase.seed k 512 445 h
  have s1 : ink x k 1536 1337=1 := (odd x k 512 445).symm.trans m
  have s2 : ink x k 2304 2006=1 := (odd x k 768 668).symm.trans s1
  have s3 : ink x k 1152 1003=1 := (even x k 1152 1003).symm.trans s2
  have s4 : ink x k 1728 1505=1 := (odd x k 576 501).symm.trans s3
  have s5 : ink x k 2592 2258=1 := (odd x k 864 752).symm.trans s4
  have s6 : ink x k 1296 1129=1 := (even x k 1296 1129).symm.trans s5
  have s7 : ink x k 1944 1694=1 := (odd x k 648 564).symm.trans s6
  have s8 : ink x k 3888 3388=1 := (even x k 1944 1694).trans s7
  have s9 : ink x k 7776 6776=1 := (even x k 3888 3388).trans s8
  have s10 : ink x k 5184 4517=1 := (odd x k 2592 2258).trans s9
  have s11 : ink x k 3456 3011=1 := (odd x k 1728 1505).trans s10
  have s12 : ink x k 6912 6022=1 := (even x k 3456 3011).trans s11
  have s13 : ink x k 13824 12044=1 := (even x k 6912 6022).trans s12
  have s14 : ink x k 9216 8029=1 := (odd x k 4608 4014).trans s13
  have s15 : ink x k 18432 16058=1 := (even x k 9216 8029).trans s14
  have s17 : ink x k 768 668=0 := (odd x k 256 222).symm.trans l
  have s18 : ink x k 384 334=0 := (even x k 384 334).symm.trans s17
  have s19 : ink x k 192 167=0 := (even x k 192 167).symm.trans s18
  have s20 : ink x k 288 251=0 := (odd x k 96 83).symm.trans s19
  have s21 : ink x k 576 502=0 := (even x k 288 251).trans s20
  have s22 : ink x k 1152 1004=0 := (even x k 576 502).trans s21
  have s23 : ink x k 768 669=0 := (odd x k 384 334).trans s22
  have s24 : ink x k 1536 1338=0 := (even x k 768 669).trans s23
  have s25 : ink x k 3072 2676=0 := (even x k 1536 1338).trans s24
  have s26 : ink x k 6144 5352=0 := (even x k 3072 2676).trans s25
  have s28 : ink x k 1024 892=0 := (even x k 512 446).trans r
  have s29 : ink x k 2048 1784=0 := (even x k 1024 892).trans s28
  have s30 : ink x k 4096 3568=0 := (even x k 2048 1784).trans s29
  have s31 : ink x k 2304 2008=0 := (even x k 1152 1004).trans s22
  have s32 : ink x k 4608 4016=0 := (even x k 2304 2008).trans s31
  have s33 : ink x k 3072 2677=0 := (odd x k 1536 1338).trans s32
  have s34 : ink x k 6144 5354=0 := (even x k 3072 2677).trans s33
  have s35 : ink x k 4096 3569=0 := (odd x k 2048 1784).trans s34
  have s36 : ink x k 8192 7137=0 := IslandRules.mid (rule x k 512 445 4096 3568 no (by decide +kernel)) s30 s35
  have s37 : ink x k 12288 10706=0 := (odd x k 4096 3568).symm.trans s36
  have s38 : ink x k 6144 5353=0 := (even x k 6144 5353).symm.trans s37
  have s39 : ink x k 12288 10705=0 := IslandRules.mid (rule x k 512 445 6144 5352 no (by decide +kernel)) s26 s38
  have s40 : ink x k 18432 16058=0 := (odd x k 6144 5352).symm.trans s39
  exact (by decide : 1≠0) (s15.symm.trans s40)
private theorem row512_493 (k : Nat) (h : Island (512*k+493)) : Route (512*k+493) := by
  apply Classical.byContradiction
  intro no
  let x := 512*k+493
  obtain ⟨l,r,m⟩ := IslandTenBase.seed k 512 493 h
  have s1 : ink x k 256 247=0 := (even x k 256 247).symm.trans r
  have s2 : ink x k 384 371=0 := (odd x k 128 123).symm.trans s1
  have s3 : ink x k 576 557=0 := (odd x k 192 185).symm.trans s2
  have s4 : ink x k 1152 1114=0 := (even x k 576 557).trans s3
  have s5 : ink x k 2304 2228=0 := (even x k 1152 1114).trans s4
  have s6 : ink x k 4608 4456=0 := (even x k 2304 2228).trans s5
  have s7 : ink x k 9216 8912=0 := (even x k 4608 4456).trans s6
  have s8 : ink x k 6144 5941=0 := (odd x k 3072 2970).trans s7
  have s9 : ink x k 12288 11882=0 := (even x k 6144 5941).trans s8
  have s10 : ink x k 8192 7921=0 := (odd x k 4096 3960).trans s9
  have s12 : ink x k 1536 1481=1 := (odd x k 512 493).symm.trans m
  have s13 : ink x k 2304 2222=1 := (odd x k 768 740).symm.trans s12
  have s14 : ink x k 1152 1111=1 := (even x k 1152 1111).symm.trans s13
  have s15 : ink x k 1728 1667=1 := (odd x k 576 555).symm.trans s14
  have s16 : ink x k 2592 2501=1 := (odd x k 864 833).symm.trans s15
  have s17 : ink x k 3888 3752=1 := (odd x k 1296 1250).symm.trans s16
  have s18 : ink x k 1944 1876=1 := (even x k 1944 1876).symm.trans s17
  have s19 : ink x k 972 938=1 := (even x k 972 938).symm.trans s18
  have s20 : ink x k 486 469=1 := (even x k 486 469).symm.trans s19
  have s21 : ink x k 729 704=1 := (odd x k 243 234).symm.trans s20
  have s22 : ink x k 1458 1408=1 := (even x k 729 704).trans s21
  have s23 : ink x k 2916 2816=1 := (even x k 1458 1408).trans s22
  have s24 : ink x k 1944 1877=1 := (odd x k 972 938).trans s23
  have s25 : ink x k 3888 3754=1 := (even x k 1944 1877).trans s24
  have s26 : ink x k 7776 7508=1 := (even x k 3888 3754).trans s25
  have s27 : ink x k 5184 5005=1 := (odd x k 2592 2502).trans s26
  have s28 : ink x k 10368 10010=1 := (even x k 5184 5005).trans s27
  have s29 : ink x k 6912 6673=1 := (odd x k 3456 3336).trans s28
  have s30 : ink x k 13824 13346=1 := (even x k 6912 6673).trans s29
  have s31 : ink x k 9216 8897=1 := (odd x k 4608 4448).trans s30
  have s32 : ink x k 6144 5931=1 := (odd x k 3072 2965).trans s31
  have s34 : ink x k 768 740=0 := (odd x k 256 246).symm.trans l
  have s35 : ink x k 384 370=0 := (even x k 384 370).symm.trans s34
  have s36 : ink x k 192 185=0 := (even x k 192 185).symm.trans s35
  have s37 : ink x k 288 278=0 := (odd x k 96 92).symm.trans s36
  have s38 : ink x k 576 556=0 := (even x k 288 278).trans s37
  have s39 : ink x k 1152 1112=0 := (even x k 576 556).trans s38
  have s40 : ink x k 2304 2224=0 := (even x k 1152 1112).trans s39
  have s41 : ink x k 4608 4448=0 := (even x k 2304 2224).trans s40
  have s42 : ink x k 3072 2965=0 := (odd x k 1536 1482).trans s41
  have s43 : ink x k 3072 2966=1 := IslandRules.right (rule x k 512 493 3072 2965 no (by decide +kernel)) s32 s42 (by decide)
  have s44 : ink x k 1536 1483=1 := (even x k 1536 1483).symm.trans s43
  have s45 : ink x k 2304 2225=1 := (odd x k 768 741).symm.trans s44
  have s46 : ink x k 3456 3338=1 := (odd x k 1152 1112).symm.trans s45
  have s47 : ink x k 1728 1669=1 := (even x k 1728 1669).symm.trans s46
  have s48 : ink x k 2592 2504=1 := (odd x k 864 834).symm.trans s47
  have s49 : ink x k 1296 1252=1 := (even x k 1296 1252).symm.trans s48
  have s50 : ink x k 648 626=1 := (even x k 648 626).symm.trans s49
  have s51 : ink x k 324 313=1 := (even x k 324 313).symm.trans s50
  have s52 : ink x k 486 470=1 := (odd x k 162 156).symm.trans s51
  have s53 : ink x k 972 940=1 := (even x k 486 470).trans s52
  have s54 : ink x k 1944 1880=1 := (even x k 972 940).trans s53
  have s55 : ink x k 1296 1253=1 := (odd x k 648 626).trans s54
  have s56 : ink x k 2592 2506=1 := (even x k 1296 1253).trans s55
  have s57 : ink x k 5184 5012=1 := (even x k 2592 2506).trans s56
  have s58 : ink x k 3456 3341=1 := (odd x k 1728 1670).trans s57
  have s59 : ink x k 2304 2227=1 := (odd x k 1152 1113).trans s58
  have s60 : ink x k 4608 4454=1 := (even x k 2304 2227).trans s59
  have s61 : ink x k 3072 2969=1 := (odd x k 1536 1484).trans s60
  have s62 : ink x k 2048 1979=1 := (odd x k 1024 989).trans s61
  have s63 : ink x k 768 742=0 := (even x k 384 371).trans s2
  have s64 : ink x k 1536 1484=0 := (even x k 768 742).trans s63
  have s65 : ink x k 1024 989=0 := (odd x k 512 494).trans s64
  have s66 : ink x k 1024 990=1 := IslandRules.right (rule x k 512 493 1024 989 no (by decide +kernel)) s62 s65 (by decide)
  have s67 : ink x k 2048 1980=1 := (even x k 1024 990).trans s66
  have s68 : ink x k 4096 3960=1 := (even x k 2048 1980).trans s67
  have s69 : ink x k 4096 3961=0 := IslandRules.right (rule x k 512 493 4096 3960 no (by decide +kernel)) s10 s68 (by decide)
  have s70 : ink x k 3888 3760=1 := (even x k 1944 1880).trans s54
  have s71 : ink x k 7776 7520=1 := (even x k 3888 3760).trans s70
  have s72 : ink x k 15552 15040=1 := (even x k 7776 7520).trans s71
  have s73 : ink x k 31104 30080=1 := (even x k 15552 15040).trans s72
  have s74 : ink x k 20736 20053=1 := (odd x k 10368 10026).trans s73
  have s75 : ink x k 41472 40106=1 := (even x k 20736 20053).trans s74
  have s76 : ink x k 27648 26737=1 := (odd x k 13824 13368).trans s75
  have s77 : ink x k 55296 53474=1 := (even x k 27648 26737).trans s76
  have s78 : ink x k 36864 35649=1 := (odd x k 18432 17824).trans s77
  have s79 : ink x k 18432 17824=0 := (even x k 9216 8912).trans s7
  have s80 : ink x k 18432 17825=1 := IslandRules.right (rule x k 512 493 18432 17824 no (by decide +kernel)) s78 s79 (by decide)
  have s81 : ink x k 12288 11883=1 := (odd x k 6144 5941).trans s80
  have s82 : ink x k 6144 5942=1 := IslandRules.right (rule x k 512 493 6144 5941 no (by decide +kernel)) s81 s8 (by decide)
  have s83 : ink x k 4096 3961=1 := (odd x k 2048 1980).trans s82
  exact (by decide : 0≠1) (s69.symm.trans s83)
private theorem row1536_45 (k : Nat) (h : Island (1536*k+45)) : Route (1536*k+45) := by
  apply Classical.byContradiction
  intro no
  let x := 1536*k+45
  obtain ⟨l,r,m⟩ := IslandTenBase.seed k 1536 45 h
  have s1 : ink x k 4608 137=1 := (odd x k 1536 45).symm.trans m
  have s2 : ink x k 6912 206=1 := (odd x k 2304 68).symm.trans s1
  have s3 : ink x k 13824 412=1 := (even x k 6912 206).trans s2
  have s4 : ink x k 27648 824=1 := (even x k 13824 412).trans s3
  have s5 : ink x k 55296 1648=1 := (even x k 27648 824).trans s4
  have s6 : ink x k 110592 3296=1 := (even x k 55296 1648).trans s5
  have s7 : ink x k 73728 2197=1 := (odd x k 36864 1098).trans s6
  have s8 : ink x k 147456 4394=1 := (even x k 73728 2197).trans s7
  have s9 : ink x k 98304 2929=1 := (odd x k 49152 1464).trans s8
  have s10 : ink x k 196608 5858=1 := (even x k 98304 2929).trans s9
  have s11 : ink x k 131072 3905=1 := (odd x k 65536 1952).trans s10
  have s13 : ink x k 3072 92=0 := (even x k 1536 46).trans r
  have s14 : ink x k 2048 61=0 := (odd x k 1024 30).trans s13
  have s15 : ink x k 4096 122=0 := (even x k 2048 61).trans s14
  have s16 : ink x k 8192 244=0 := (even x k 4096 122).trans s15
  have s17 : ink x k 16384 488=0 := (even x k 8192 244).trans s16
  have s18 : ink x k 32768 976=0 := (even x k 16384 488).trans s17
  have s19 : ink x k 65536 1952=0 := (even x k 32768 976).trans s18
  have s20 : ink x k 65536 1953=1 := IslandRules.right (rule x k 1536 45 65536 1952 no (by decide +kernel)) s11 s19 (by decide)
  have s21 : ink x k 98304 2930=1 := (odd x k 32768 976).symm.trans s20
  have s22 : ink x k 49152 1465=1 := (even x k 49152 1465).symm.trans s21
  have s23 : ink x k 73728 2198=1 := (odd x k 24576 732).symm.trans s22
  have s24 : ink x k 36864 1099=1 := (even x k 36864 1099).symm.trans s23
  have s25 : ink x k 55296 1649=1 := (odd x k 18432 549).symm.trans s24
  have s26 : ink x k 82944 2474=1 := (odd x k 27648 824).symm.trans s25
  have s27 : ink x k 41472 1237=1 := (even x k 41472 1237).symm.trans s26
  have s28 : ink x k 62208 1856=1 := (odd x k 20736 618).symm.trans s27
  have s29 : ink x k 31104 928=1 := (even x k 31104 928).symm.trans s28
  have s30 : ink x k 15552 464=1 := (even x k 15552 464).symm.trans s29
  have s31 : ink x k 7776 232=1 := (even x k 7776 232).symm.trans s30
  have s32 : ink x k 3888 116=1 := (even x k 3888 116).symm.trans s31
  have s33 : ink x k 1944 58=1 := (even x k 1944 58).symm.trans s32
  have s35 : ink x k 3072 90=0 := (even x k 1536 45).trans l
  have s36 : ink x k 6144 180=0 := (even x k 3072 90).trans s35
  have s37 : ink x k 12288 360=0 := (even x k 6144 180).trans s36
  have s38 : ink x k 24576 720=0 := (even x k 12288 360).trans s37
  have s39 : ink x k 49152 1440=0 := (even x k 24576 720).trans s38
  have s40 : ink x k 768 23=0 := (even x k 768 23).symm.trans r
  have s41 : ink x k 512 15=0 := (odd x k 256 7).trans s40
  have s42 : ink x k 1024 30=0 := (even x k 512 15).trans s41
  have s43 : ink x k 2048 60=0 := (even x k 1024 30).trans s42
  have s44 : ink x k 4096 120=0 := (even x k 2048 60).trans s43
  have s45 : ink x k 8192 240=0 := (even x k 4096 120).trans s44
  have s46 : ink x k 2304 68=0 := (odd x k 768 22).symm.trans l
  have s47 : ink x k 4608 136=0 := (even x k 2304 68).trans s46
  have s48 : ink x k 9216 272=0 := (even x k 4608 136).trans s47
  have s49 : ink x k 6144 181=0 := (odd x k 3072 90).trans s48
  have s50 : ink x k 12288 362=0 := (even x k 6144 181).trans s49
  have s51 : ink x k 8192 241=0 := (odd x k 4096 120).trans s50
  have s52 : ink x k 16384 481=0 := IslandRules.mid (rule x k 1536 45 8192 240 no (by decide +kernel)) s45 s51
  have s53 : ink x k 24576 722=0 := (odd x k 8192 240).symm.trans s52
  have s54 : ink x k 12288 361=0 := (even x k 12288 361).symm.trans s53
  have s55 : ink x k 24576 721=0 := IslandRules.mid (rule x k 1536 45 12288 360 no (by decide +kernel)) s37 s54
  have s56 : ink x k 49152 1441=0 := IslandRules.mid (rule x k 1536 45 24576 720 no (by decide +kernel)) s38 s55
  have s57 : ink x k 98304 2881=0 := IslandRules.mid (rule x k 1536 45 49152 1440 no (by decide +kernel)) s39 s56
  have s58 : ink x k 147456 4322=0 := (odd x k 49152 1440).symm.trans s57
  have s59 : ink x k 73728 2161=0 := (even x k 73728 2161).symm.trans s58
  have s60 : ink x k 110592 3242=0 := (odd x k 36864 1080).symm.trans s59
  have s61 : ink x k 55296 1621=0 := (even x k 55296 1621).symm.trans s60
  have s62 : ink x k 82944 2432=0 := (odd x k 27648 810).symm.trans s61
  have s63 : ink x k 41472 1216=0 := (even x k 41472 1216).symm.trans s62
  have s64 : ink x k 20736 608=0 := (even x k 20736 608).symm.trans s63
  have s65 : ink x k 10368 304=0 := (even x k 10368 304).symm.trans s64
  have s66 : ink x k 5184 152=0 := (even x k 5184 152).symm.trans s65
  have s67 : ink x k 2592 76=0 := (even x k 2592 76).symm.trans s66
  have s68 : ink x k 1296 38=0 := (even x k 1296 38).symm.trans s67
  have s69 : ink x k 648 19=0 := (even x k 648 19).symm.trans s68
  have s70 : ink x k 972 29=0 := (odd x k 324 9).symm.trans s69
  have s71 : ink x k 1944 58=0 := (even x k 972 29).trans s70
  exact (by decide : 1≠0) (s33.symm.trans s71)
private theorem row1536_557 (k : Nat) (h : Island (1536*k+557)) : Route (1536*k+557) := by
  apply Classical.byContradiction
  intro no
  let x := 1536*k+557
  obtain ⟨l,r,m⟩ := IslandTenBase.seed k 1536 557 h
  have s1 : ink x k 2048 743=1 := (odd x k 1024 371).trans m
  have s3 : ink x k 1024 371=0 := (odd x k 512 185).trans l
  have s4 : ink x k 1024 372=1 := IslandRules.right (rule x k 1536 557 1024 371 no (by decide +kernel)) s1 s3 (by decide)
  have s5 : ink x k 2048 744=1 := (even x k 1024 372).trans s4
  have s6 : ink x k 4096 1487=1 := IslandRules.mid (rule x k 1536 557 2048 743 no (by decide +kernel)) s1 s5
  have s7 : ink x k 8192 2974=1 := (even x k 4096 1487).trans s6
  have s8 : ink x k 4096 1488=1 := (even x k 2048 744).trans s5
  have s9 : ink x k 8192 2975=1 := IslandRules.mid (rule x k 1536 557 4096 1487 no (by decide +kernel)) s6 s8
  have s10 : ink x k 16384 5949=1 := IslandRules.mid (rule x k 1536 557 8192 2974 no (by decide +kernel)) s7 s9
  have s11 : ink x k 16384 5950=1 := (even x k 8192 2975).trans s9
  have s12 : ink x k 32768 11899=1 := IslandRules.mid (rule x k 1536 557 16384 5949 no (by decide +kernel)) s10 s11
  have s13 : ink x k 49152 17849=1 := (odd x k 16384 5949).symm.trans s12
  have s14 : ink x k 73728 26774=1 := (odd x k 24576 8924).symm.trans s13
  have s15 : ink x k 36864 13387=1 := (even x k 36864 13387).symm.trans s14
  have s16 : ink x k 55296 20081=1 := (odd x k 18432 6693).symm.trans s15
  have s17 : ink x k 82944 30122=1 := (odd x k 27648 10040).symm.trans s16
  have s18 : ink x k 41472 15061=1 := (even x k 41472 15061).symm.trans s17
  have s19 : ink x k 62208 22592=1 := (odd x k 20736 7530).symm.trans s18
  have s20 : ink x k 31104 11296=1 := (even x k 31104 11296).symm.trans s19
  have s21 : ink x k 15552 5648=1 := (even x k 15552 5648).symm.trans s20
  have s22 : ink x k 7776 2824=1 := (even x k 7776 2824).symm.trans s21
  have s23 : ink x k 3888 1412=1 := (even x k 3888 1412).symm.trans s22
  have s24 : ink x k 1944 706=1 := (even x k 1944 706).symm.trans s23
  have s25 : ink x k 972 353=1 := (even x k 972 353).symm.trans s24
  have s26 : ink x k 1458 530=1 := (odd x k 486 176).symm.trans s25
  have s27 : ink x k 2916 1060=1 := (even x k 1458 530).trans s26
  have s28 : ink x k 5832 2120=1 := (even x k 2916 1060).trans s27
  have s29 : ink x k 11664 4240=1 := (even x k 5832 2120).trans s28
  have s30 : ink x k 2304 836=0 := (odd x k 768 278).symm.trans l
  have s31 : ink x k 1152 418=0 := (even x k 1152 418).symm.trans s30
  have s32 : ink x k 576 209=0 := (even x k 576 209).symm.trans s31
  have s33 : ink x k 864 314=0 := (odd x k 288 104).symm.trans s32
  have s34 : ink x k 1728 628=0 := (even x k 864 314).trans s33
  have s35 : ink x k 3456 1256=0 := (even x k 1728 628).trans s34
  have s36 : ink x k 6912 2512=0 := (even x k 3456 1256).trans s35
  have s37 : ink x k 13824 5024=0 := (even x k 6912 2512).trans s36
  have s38 : ink x k 9216 3349=0 := (odd x k 4608 1674).trans s37
  have s39 : ink x k 18432 6698=0 := (even x k 9216 3349).trans s38
  have s40 : ink x k 12288 4465=0 := (odd x k 6144 2232).trans s39
  have s41 : ink x k 24576 8930=0 := (even x k 12288 4465).trans s40
  have s42 : ink x k 16384 5953=0 := (odd x k 8192 2976).trans s41
  have s43 : ink x k 8192 2976=1 := (even x k 4096 1488).trans s8
  have s44 : ink x k 8192 2977=0 := IslandRules.right (rule x k 1536 557 8192 2976 no (by decide +kernel)) s42 s43 (by decide)
  have s45 : ink x k 12288 4466=0 := (odd x k 4096 1488).symm.trans s44
  have s46 : ink x k 6144 2233=0 := (even x k 6144 2233).symm.trans s45
  have s47 : ink x k 9216 3350=0 := (odd x k 3072 1116).symm.trans s46
  have s48 : ink x k 18432 6699=0 := IslandRules.mid (rule x k 1536 557 9216 3349 no (by decide +kernel)) s38 s47
  have s49 : ink x k 27648 10049=0 := (odd x k 9216 3349).symm.trans s48
  have s50 : ink x k 41472 15074=0 := (odd x k 13824 5024).symm.trans s49
  have s51 : ink x k 20736 7537=0 := (even x k 20736 7537).symm.trans s50
  have s52 : ink x k 31104 11306=0 := (odd x k 10368 3768).symm.trans s51
  have s53 : ink x k 15552 5653=0 := (even x k 15552 5653).symm.trans s52
  have s54 : ink x k 23328 8480=0 := (odd x k 7776 2826).symm.trans s53
  have s55 : ink x k 11664 4240=0 := (even x k 11664 4240).symm.trans s54
  exact (by decide : 1≠0) (s29.symm.trans s55)
private theorem row1536_1069 (k : Nat) (h : Island (1536*k+1069)) : Route (1536*k+1069) := by
  apply Classical.byContradiction
  intro no
  let x := 1536*k+1069
  obtain ⟨l,r,m⟩ := IslandTenBase.seed k 1536 1069 h
  have s1 : ink x k 4608 3209=1 := (odd x k 1536 1069).symm.trans m
  have s2 : ink x k 6912 4814=1 := (odd x k 2304 1604).symm.trans s1
  have s3 : ink x k 3456 2407=1 := (even x k 3456 2407).symm.trans s2
  have s4 : ink x k 5184 3611=1 := (odd x k 1728 1203).symm.trans s3
  have s5 : ink x k 7776 5417=1 := (odd x k 2592 1805).symm.trans s4
  have s6 : ink x k 15552 10834=1 := (even x k 7776 5417).trans s5
  have s7 : ink x k 31104 21668=1 := (even x k 15552 10834).trans s6
  have s8 : ink x k 62208 43336=1 := (even x k 31104 21668).trans s7
  have s9 : ink x k 124416 86672=1 := (even x k 62208 43336).trans s8
  have s10 : ink x k 82944 57781=1 := (odd x k 41472 28890).trans s9
  have s11 : ink x k 165888 115562=1 := (even x k 82944 57781).trans s10
  have s12 : ink x k 110592 77041=1 := (odd x k 55296 38520).trans s11
  have s13 : ink x k 221184 154082=1 := (even x k 110592 77041).trans s12
  have s14 : ink x k 147456 102721=1 := (odd x k 73728 51360).trans s13
  have s15 : ink x k 294912 205442=1 := (even x k 147456 102721).trans s14
  have s16 : ink x k 196608 136961=1 := (odd x k 98304 68480).trans s15
  have s18 : ink x k 3072 2140=0 := (even x k 1536 1070).trans r
  have s19 : ink x k 6144 4280=0 := (even x k 3072 2140).trans s18
  have s20 : ink x k 12288 8560=0 := (even x k 6144 4280).trans s19
  have s21 : ink x k 24576 17120=0 := (even x k 12288 8560).trans s20
  have s22 : ink x k 49152 34240=0 := (even x k 24576 17120).trans s21
  have s23 : ink x k 98304 68480=0 := (even x k 49152 34240).trans s22
  have s24 : ink x k 65536 45653=0 := (odd x k 32768 22826).trans s23
  have s25 : ink x k 16384 11413=0 := (odd x k 8192 5706).trans s21
  have s27 : ink x k 2304 1604=0 := (odd x k 768 534).symm.trans l
  have s28 : ink x k 1152 802=0 := (even x k 1152 802).symm.trans s27
  have s29 : ink x k 576 401=0 := (even x k 576 401).symm.trans s28
  have s30 : ink x k 864 602=0 := (odd x k 288 200).symm.trans s29
  have s31 : ink x k 1728 1204=0 := (even x k 864 602).trans s30
  have s32 : ink x k 3456 2408=0 := (even x k 1728 1204).trans s31
  have s33 : ink x k 6912 4816=0 := (even x k 3456 2408).trans s32
  have s34 : ink x k 13824 9632=0 := (even x k 6912 4816).trans s33
  have s35 : ink x k 9216 6421=0 := (odd x k 4608 3210).trans s34
  have s36 : ink x k 18432 12842=0 := (even x k 9216 6421).trans s35
  have s37 : ink x k 12288 8561=0 := (odd x k 6144 4280).trans s36
  have s38 : ink x k 8192 5707=0 := (odd x k 4096 2853).trans s37
  have s39 : ink x k 16384 11414=0 := (even x k 8192 5707).trans s38
  have s40 : ink x k 32768 22827=0 := IslandRules.mid (rule x k 1536 1069 16384 11413 no (by decide +kernel)) s25 s39
  have s41 : ink x k 65536 45654=0 := (even x k 32768 22827).trans s40
  have s42 : ink x k 131072 91307=0 := IslandRules.mid (rule x k 1536 1069 65536 45653 no (by decide +kernel)) s24 s41
  have s43 : ink x k 196608 136961=0 := (odd x k 65536 45653).symm.trans s42
  exact (by decide : 1≠0) (s16.symm.trans s43)
private theorem row1536_109 (k : Nat) (h : Island (1536*k+109)) : Route (1536*k+109) := by
  apply Classical.byContradiction
  intro no
  let x := 1536*k+109
  obtain ⟨l,r,m⟩ := IslandTenBase.seed k 1536 109 h
  have s1 : ink x k 4608 329=1 := (odd x k 1536 109).symm.trans m
  have s2 : ink x k 6912 494=1 := (odd x k 2304 164).symm.trans s1
  have s3 : ink x k 3456 247=1 := (even x k 3456 247).symm.trans s2
  have s4 : ink x k 5184 371=1 := (odd x k 1728 123).symm.trans s3
  have s5 : ink x k 7776 557=1 := (odd x k 2592 185).symm.trans s4
  have s6 : ink x k 15552 1114=1 := (even x k 7776 557).trans s5
  have s7 : ink x k 31104 2228=1 := (even x k 15552 1114).trans s6
  have s8 : ink x k 62208 4456=1 := (even x k 31104 2228).trans s7
  have s9 : ink x k 124416 8912=1 := (even x k 62208 4456).trans s8
  have s10 : ink x k 82944 5941=1 := (odd x k 41472 2970).trans s9
  have s11 : ink x k 165888 11882=1 := (even x k 82944 5941).trans s10
  have s12 : ink x k 110592 7921=1 := (odd x k 55296 3960).trans s11
  have s13 : ink x k 221184 15842=1 := (even x k 110592 7921).trans s12
  have s14 : ink x k 147456 10561=1 := (odd x k 73728 5280).trans s13
  have s15 : ink x k 294912 21122=1 := (even x k 147456 10561).trans s14
  have s16 : ink x k 196608 14081=1 := (odd x k 98304 7040).trans s15
  have s18 : ink x k 3072 220=0 := (even x k 1536 110).trans r
  have s19 : ink x k 6144 440=0 := (even x k 3072 220).trans s18
  have s20 : ink x k 12288 880=0 := (even x k 6144 440).trans s19
  have s21 : ink x k 24576 1760=0 := (even x k 12288 880).trans s20
  have s22 : ink x k 49152 3520=0 := (even x k 24576 1760).trans s21
  have s23 : ink x k 98304 7040=0 := (even x k 49152 3520).trans s22
  have s24 : ink x k 65536 4693=0 := (odd x k 32768 2346).trans s23
  have s25 : ink x k 16384 1173=0 := (odd x k 8192 586).trans s21
  have s27 : ink x k 2304 164=0 := (odd x k 768 54).symm.trans l
  have s28 : ink x k 1152 82=0 := (even x k 1152 82).symm.trans s27
  have s29 : ink x k 576 41=0 := (even x k 576 41).symm.trans s28
  have s30 : ink x k 864 62=0 := (odd x k 288 20).symm.trans s29
  have s31 : ink x k 1728 124=0 := (even x k 864 62).trans s30
  have s32 : ink x k 3456 248=0 := (even x k 1728 124).trans s31
  have s33 : ink x k 6912 496=0 := (even x k 3456 248).trans s32
  have s34 : ink x k 13824 992=0 := (even x k 6912 496).trans s33
  have s35 : ink x k 9216 661=0 := (odd x k 4608 330).trans s34
  have s36 : ink x k 18432 1322=0 := (even x k 9216 661).trans s35
  have s37 : ink x k 12288 881=0 := (odd x k 6144 440).trans s36
  have s38 : ink x k 8192 587=0 := (odd x k 4096 293).trans s37
  have s39 : ink x k 16384 1174=0 := (even x k 8192 587).trans s38
  have s40 : ink x k 32768 2347=0 := IslandRules.mid (rule x k 1536 109 16384 1173 no (by decide +kernel)) s25 s39
  have s41 : ink x k 65536 4694=0 := (even x k 32768 2347).trans s40
  have s42 : ink x k 131072 9387=0 := IslandRules.mid (rule x k 1536 109 65536 4693 no (by decide +kernel)) s24 s41
  have s43 : ink x k 196608 14081=0 := (odd x k 65536 4693).symm.trans s42
  exact (by decide : 1≠0) (s16.symm.trans s43)
private theorem row1536_621 (k : Nat) (h : Island (1536*k+621)) : Route (1536*k+621) := by
  apply Classical.byContradiction
  intro no
  let x := 1536*k+621
  obtain ⟨l,r,m⟩ := IslandTenBase.seed k 1536 621 h
  have s1 : ink x k 4608 1865=1 := (odd x k 1536 621).symm.trans m
  have s2 : ink x k 6912 2798=1 := (odd x k 2304 932).symm.trans s1
  have s3 : ink x k 3456 1399=1 := (even x k 3456 1399).symm.trans s2
  have s4 : ink x k 5184 2099=1 := (odd x k 1728 699).symm.trans s3
  have s5 : ink x k 7776 3149=1 := (odd x k 2592 1049).symm.trans s4
  have s6 : ink x k 15552 6298=1 := (even x k 7776 3149).trans s5
  have s7 : ink x k 31104 12596=1 := (even x k 15552 6298).trans s6
  have s8 : ink x k 62208 25192=1 := (even x k 31104 12596).trans s7
  have s9 : ink x k 124416 50384=1 := (even x k 62208 25192).trans s8
  have s10 : ink x k 82944 33589=1 := (odd x k 41472 16794).trans s9
  have s11 : ink x k 165888 67178=1 := (even x k 82944 33589).trans s10
  have s12 : ink x k 110592 44785=1 := (odd x k 55296 22392).trans s11
  have s13 : ink x k 221184 89570=1 := (even x k 110592 44785).trans s12
  have s14 : ink x k 147456 59713=1 := (odd x k 73728 29856).trans s13
  have s15 : ink x k 294912 119426=1 := (even x k 147456 59713).trans s14
  have s16 : ink x k 196608 79617=1 := (odd x k 98304 39808).trans s15
  have s18 : ink x k 3072 1244=0 := (even x k 1536 622).trans r
  have s19 : ink x k 6144 2488=0 := (even x k 3072 1244).trans s18
  have s20 : ink x k 12288 4976=0 := (even x k 6144 2488).trans s19
  have s21 : ink x k 24576 9952=0 := (even x k 12288 4976).trans s20
  have s22 : ink x k 49152 19904=0 := (even x k 24576 9952).trans s21
  have s23 : ink x k 98304 39808=0 := (even x k 49152 19904).trans s22
  have s24 : ink x k 98304 39809=1 := IslandRules.right (rule x k 1536 621 98304 39808 no (by decide +kernel)) s16 s23 (by decide)
  have s25 : ink x k 49152 19905=1 := IslandRules.right (rule x k 1536 621 49152 19904 no (by decide +kernel)) s24 s22 (by decide)
  have s26 : ink x k 24576 9953=1 := IslandRules.right (rule x k 1536 621 24576 9952 no (by decide +kernel)) s25 s21 (by decide)
  have s27 : ink x k 16384 6635=1 := (odd x k 8192 3317).trans s26
  have s28 : ink x k 8192 3317=0 := (odd x k 4096 1658).trans s20
  have s29 : ink x k 8192 3318=1 := IslandRules.right (rule x k 1536 621 8192 3317 no (by decide +kernel)) s27 s28 (by decide)
  have s30 : ink x k 4096 1659=1 := (even x k 4096 1659).symm.trans s29
  have s31 : ink x k 6144 2489=1 := (odd x k 2048 829).symm.trans s30
  have s32 : ink x k 9216 3734=1 := (odd x k 3072 1244).symm.trans s31
  have s33 : ink x k 4608 1867=1 := (even x k 4608 1867).symm.trans s32
  have s34 : ink x k 6912 2801=1 := (odd x k 2304 933).symm.trans s33
  have s35 : ink x k 10368 4202=1 := (odd x k 3456 1400).symm.trans s34
  have s36 : ink x k 5184 2101=1 := (even x k 5184 2101).symm.trans s35
  have s37 : ink x k 7776 3152=1 := (odd x k 2592 1050).symm.trans s36
  have s39 : ink x k 3072 1242=0 := (even x k 1536 621).trans l
  have s40 : ink x k 6144 2484=0 := (even x k 3072 1242).trans s39
  have s41 : ink x k 12288 4968=0 := (even x k 6144 2484).trans s40
  have s42 : ink x k 24576 9936=0 := (even x k 12288 4968).trans s41
  have s43 : ink x k 49152 19872=0 := (even x k 24576 9936).trans s42
  have s44 : ink x k 768 311=0 := (even x k 768 311).symm.trans r
  have s45 : ink x k 512 207=0 := (odd x k 256 103).trans s44
  have s46 : ink x k 1024 414=0 := (even x k 512 207).trans s45
  have s47 : ink x k 2048 828=0 := (even x k 1024 414).trans s46
  have s48 : ink x k 4096 1656=0 := (even x k 2048 828).trans s47
  have s49 : ink x k 8192 3312=0 := (even x k 4096 1656).trans s48
  have s50 : ink x k 2304 932=0 := (odd x k 768 310).symm.trans l
  have s51 : ink x k 4608 1864=0 := (even x k 2304 932).trans s50
  have s52 : ink x k 9216 3728=0 := (even x k 4608 1864).trans s51
  have s53 : ink x k 6144 2485=0 := (odd x k 3072 1242).trans s52
  have s54 : ink x k 12288 4970=0 := (even x k 6144 2485).trans s53
  have s55 : ink x k 8192 3313=0 := (odd x k 4096 1656).trans s54
  have s56 : ink x k 16384 6625=0 := IslandRules.mid (rule x k 1536 621 8192 3312 no (by decide +kernel)) s49 s55
  have s57 : ink x k 24576 9938=0 := (odd x k 8192 3312).symm.trans s56
  have s58 : ink x k 12288 4969=0 := (even x k 12288 4969).symm.trans s57
  have s59 : ink x k 24576 9937=0 := IslandRules.mid (rule x k 1536 621 12288 4968 no (by decide +kernel)) s41 s58
  have s60 : ink x k 49152 19873=0 := IslandRules.mid (rule x k 1536 621 24576 9936 no (by decide +kernel)) s42 s59
  have s61 : ink x k 98304 39745=0 := IslandRules.mid (rule x k 1536 621 49152 19872 no (by decide +kernel)) s43 s60
  have s62 : ink x k 147456 59618=0 := (odd x k 49152 19872).symm.trans s61
  have s63 : ink x k 73728 29809=0 := (even x k 73728 29809).symm.trans s62
  have s64 : ink x k 110592 44714=0 := (odd x k 36864 14904).symm.trans s63
  have s65 : ink x k 55296 22357=0 := (even x k 55296 22357).symm.trans s64
  have s66 : ink x k 82944 33536=0 := (odd x k 27648 11178).symm.trans s65
  have s67 : ink x k 41472 16768=0 := (even x k 41472 16768).symm.trans s66
  have s68 : ink x k 20736 8384=0 := (even x k 20736 8384).symm.trans s67
  have s69 : ink x k 10368 4192=0 := (even x k 10368 4192).symm.trans s68
  have s70 : ink x k 5184 2096=0 := (even x k 5184 2096).symm.trans s69
  have s71 : ink x k 2592 1048=0 := (even x k 2592 1048).symm.trans s70
  have s72 : ink x k 1296 524=0 := (even x k 1296 524).symm.trans s71
  have s73 : ink x k 648 262=0 := (even x k 648 262).symm.trans s72
  have s74 : ink x k 324 131=0 := (even x k 324 131).symm.trans s73
  have s75 : ink x k 486 197=0 := (odd x k 162 65).symm.trans s74
  have s76 : ink x k 972 394=0 := (even x k 486 197).trans s75
  have s77 : ink x k 1944 788=0 := (even x k 972 394).trans s76
  have s78 : ink x k 3888 1576=0 := (even x k 1944 788).trans s77
  have s79 : ink x k 7776 3152=0 := (even x k 3888 1576).trans s78
  exact (by decide : 1≠0) (s37.symm.trans s79)
private theorem row1536_1133 (k : Nat) (h : Island (1536*k+1133)) : Route (1536*k+1133) := by
  apply Classical.byContradiction
  intro no
  let x := 1536*k+1133
  obtain ⟨l,r,m⟩ := IslandTenBase.seed k 1536 1133 h
  have s1 : ink x k 4608 3401=1 := (odd x k 1536 1133).symm.trans m
  have s2 : ink x k 6912 5102=1 := (odd x k 2304 1700).symm.trans s1
  have s3 : ink x k 3456 2551=1 := (even x k 3456 2551).symm.trans s2
  have s4 : ink x k 5184 3827=1 := (odd x k 1728 1275).symm.trans s3
  have s5 : ink x k 7776 5741=1 := (odd x k 2592 1913).symm.trans s4
  have s6 : ink x k 11664 8612=1 := (odd x k 3888 2870).symm.trans s5
  have s7 : ink x k 5832 4306=1 := (even x k 5832 4306).symm.trans s6
  have s8 : ink x k 2916 2153=1 := (even x k 2916 2153).symm.trans s7
  have s9 : ink x k 4374 3230=1 := (odd x k 1458 1076).symm.trans s8
  have s10 : ink x k 8748 6460=1 := (even x k 4374 3230).trans s9
  have s11 : ink x k 17496 12920=1 := (even x k 8748 6460).trans s10
  have s12 : ink x k 34992 25840=1 := (even x k 17496 12920).trans s11
  have s13 : ink x k 69984 51680=1 := (even x k 34992 25840).trans s12
  have s14 : ink x k 46656 34453=1 := (odd x k 23328 17226).trans s13
  have s15 : ink x k 93312 68906=1 := (even x k 46656 34453).trans s14
  have s16 : ink x k 62208 45937=1 := (odd x k 31104 22968).trans s15
  have s17 : ink x k 124416 91874=1 := (even x k 62208 45937).trans s16
  have s18 : ink x k 82944 61249=1 := (odd x k 41472 30624).trans s17
  have s19 : ink x k 165888 122498=1 := (even x k 82944 61249).trans s18
  have s21 : ink x k 2304 1700=0 := (odd x k 768 566).symm.trans l
  have s22 : ink x k 1152 850=0 := (even x k 1152 850).symm.trans s21
  have s23 : ink x k 576 425=0 := (even x k 576 425).symm.trans s22
  have s24 : ink x k 864 638=0 := (odd x k 288 212).symm.trans s23
  have s25 : ink x k 1728 1276=0 := (even x k 864 638).trans s24
  have s26 : ink x k 3456 2552=0 := (even x k 1728 1276).trans s25
  have s27 : ink x k 6912 5104=0 := (even x k 3456 2552).trans s26
  have s28 : ink x k 13824 10208=0 := (even x k 6912 5104).trans s27
  have s29 : ink x k 27648 20416=0 := (even x k 13824 10208).trans s28
  have s30 : ink x k 55296 40832=0 := (even x k 27648 20416).trans s29
  have s31 : ink x k 36864 27221=0 := (odd x k 18432 13610).trans s30
  have s32 : ink x k 24576 18147=0 := (odd x k 12288 9073).trans s31
  have s33 : ink x k 9216 6805=0 := (odd x k 4608 3402).trans s28
  have s34 : ink x k 18432 13610=0 := (even x k 9216 6805).trans s33
  have s35 : ink x k 12288 9073=0 := (odd x k 6144 4536).trans s34
  have s36 : ink x k 24576 18146=0 := (even x k 12288 9073).trans s35
  have s37 : ink x k 16384 12097=0 := (odd x k 8192 6048).trans s36
  have s38 : ink x k 2048 1511=1 := (odd x k 1024 755).trans m
  have s39 : ink x k 1024 755=0 := (odd x k 512 377).trans l
  have s40 : ink x k 1024 756=1 := IslandRules.right (rule x k 1536 1133 1024 755 no (by decide +kernel)) s38 s39 (by decide)
  have s41 : ink x k 2048 1512=1 := (even x k 1024 756).trans s40
  have s42 : ink x k 4096 3024=1 := (even x k 2048 1512).trans s41
  have s43 : ink x k 8192 6048=1 := (even x k 4096 3024).trans s42
  have s44 : ink x k 8192 6049=0 := IslandRules.right (rule x k 1536 1133 8192 6048 no (by decide +kernel)) s37 s43 (by decide)
  have s45 : ink x k 12288 9074=0 := (odd x k 4096 3024).symm.trans s44
  have s46 : ink x k 24576 18148=0 := (even x k 12288 9074).trans s45
  have s47 : ink x k 49152 36295=0 := IslandRules.mid (rule x k 1536 1133 24576 18147 no (by decide +kernel)) s32 s46
  have s48 : ink x k 73728 54443=0 := (odd x k 24576 18147).symm.trans s47
  have s49 : ink x k 110592 81665=0 := (odd x k 36864 27221).symm.trans s48
  have s50 : ink x k 165888 122498=0 := (odd x k 55296 40832).symm.trans s49
  exact (by decide : 1≠0) (s19.symm.trans s50)
private theorem row1536_173 (k : Nat) (h : Island (1536*k+173)) : Route (1536*k+173) := by
  apply Classical.byContradiction
  intro no
  let x := 1536*k+173
  obtain ⟨l,r,m⟩ := IslandTenBase.seed k 1536 173 h
  have s1 : ink x k 2048 231=1 := (odd x k 1024 115).trans m
  have s3 : ink x k 1024 115=0 := (odd x k 512 57).trans l
  have s4 : ink x k 1024 116=1 := IslandRules.right (rule x k 1536 173 1024 115 no (by decide +kernel)) s1 s3 (by decide)
  have s5 : ink x k 2048 232=1 := (even x k 1024 116).trans s4
  have s6 : ink x k 4096 463=1 := IslandRules.mid (rule x k 1536 173 2048 231 no (by decide +kernel)) s1 s5
  have s7 : ink x k 8192 926=1 := (even x k 4096 463).trans s6
  have s8 : ink x k 4096 464=1 := (even x k 2048 232).trans s5
  have s9 : ink x k 8192 927=1 := IslandRules.mid (rule x k 1536 173 4096 463 no (by decide +kernel)) s6 s8
  have s10 : ink x k 16384 1853=1 := IslandRules.mid (rule x k 1536 173 8192 926 no (by decide +kernel)) s7 s9
  have s11 : ink x k 16384 1854=1 := (even x k 8192 927).trans s9
  have s12 : ink x k 32768 3707=1 := IslandRules.mid (rule x k 1536 173 16384 1853 no (by decide +kernel)) s10 s11
  have s13 : ink x k 49152 5561=1 := (odd x k 16384 1853).symm.trans s12
  have s14 : ink x k 73728 8342=1 := (odd x k 24576 2780).symm.trans s13
  have s15 : ink x k 36864 4171=1 := (even x k 36864 4171).symm.trans s14
  have s16 : ink x k 55296 6257=1 := (odd x k 18432 2085).symm.trans s15
  have s17 : ink x k 82944 9386=1 := (odd x k 27648 3128).symm.trans s16
  have s18 : ink x k 41472 4693=1 := (even x k 41472 4693).symm.trans s17
  have s19 : ink x k 62208 7040=1 := (odd x k 20736 2346).symm.trans s18
  have s20 : ink x k 31104 3520=1 := (even x k 31104 3520).symm.trans s19
  have s21 : ink x k 15552 1760=1 := (even x k 15552 1760).symm.trans s20
  have s22 : ink x k 7776 880=1 := (even x k 7776 880).symm.trans s21
  have s23 : ink x k 3888 440=1 := (even x k 3888 440).symm.trans s22
  have s24 : ink x k 1944 220=1 := (even x k 1944 220).symm.trans s23
  have s25 : ink x k 972 110=1 := (even x k 972 110).symm.trans s24
  have s26 : ink x k 486 55=1 := (even x k 486 55).symm.trans s25
  have s27 : ink x k 729 83=1 := (odd x k 243 27).symm.trans s26
  have s28 : ink x k 1458 166=1 := (even x k 729 83).trans s27
  have s29 : ink x k 2916 332=1 := (even x k 1458 166).trans s28
  have s30 : ink x k 2304 260=0 := (odd x k 768 86).symm.trans l
  have s31 : ink x k 1152 130=0 := (even x k 1152 130).symm.trans s30
  have s32 : ink x k 576 65=0 := (even x k 576 65).symm.trans s31
  have s33 : ink x k 864 98=0 := (odd x k 288 32).symm.trans s32
  have s34 : ink x k 1728 196=0 := (even x k 864 98).trans s33
  have s35 : ink x k 3456 392=0 := (even x k 1728 196).trans s34
  have s36 : ink x k 6912 784=0 := (even x k 3456 392).trans s35
  have s37 : ink x k 13824 1568=0 := (even x k 6912 784).trans s36
  have s38 : ink x k 9216 1045=0 := (odd x k 4608 522).trans s37
  have s39 : ink x k 18432 2090=0 := (even x k 9216 1045).trans s38
  have s40 : ink x k 12288 1393=0 := (odd x k 6144 696).trans s39
  have s41 : ink x k 24576 2786=0 := (even x k 12288 1393).trans s40
  have s42 : ink x k 16384 1857=0 := (odd x k 8192 928).trans s41
  have s43 : ink x k 8192 928=1 := (even x k 4096 464).trans s8
  have s44 : ink x k 8192 929=0 := IslandRules.right (rule x k 1536 173 8192 928 no (by decide +kernel)) s42 s43 (by decide)
  have s45 : ink x k 12288 1394=0 := (odd x k 4096 464).symm.trans s44
  have s46 : ink x k 6144 697=0 := (even x k 6144 697).symm.trans s45
  have s47 : ink x k 9216 1046=0 := (odd x k 3072 348).symm.trans s46
  have s48 : ink x k 4608 523=0 := (even x k 4608 523).symm.trans s47
  have s49 : ink x k 6912 785=0 := (odd x k 2304 261).symm.trans s48
  have s50 : ink x k 10368 1178=0 := (odd x k 3456 392).symm.trans s49
  have s51 : ink x k 5184 589=0 := (even x k 5184 589).symm.trans s50
  have s52 : ink x k 7776 884=0 := (odd x k 2592 294).symm.trans s51
  have s53 : ink x k 3888 442=0 := (even x k 3888 442).symm.trans s52
  have s54 : ink x k 1944 221=0 := (even x k 1944 221).symm.trans s53
  have s55 : ink x k 2916 332=0 := (odd x k 972 110).symm.trans s54
  exact (by decide : 1≠0) (s29.symm.trans s55)
private theorem row1536_685 (k : Nat) (h : Island (1536*k+685)) : Route (1536*k+685) := by
  apply Classical.byContradiction
  intro no
  let x := 1536*k+685
  obtain ⟨l,r,m⟩ := IslandTenBase.seed k 1536 685 h
  have s1 : ink x k 4608 2057=1 := (odd x k 1536 685).symm.trans m
  have s2 : ink x k 6912 3086=1 := (odd x k 2304 1028).symm.trans s1
  have s3 : ink x k 3456 1543=1 := (even x k 3456 1543).symm.trans s2
  have s4 : ink x k 5184 2315=1 := (odd x k 1728 771).symm.trans s3
  have s5 : ink x k 7776 3473=1 := (odd x k 2592 1157).symm.trans s4
  have s6 : ink x k 15552 6946=1 := (even x k 7776 3473).trans s5
  have s7 : ink x k 31104 13892=1 := (even x k 15552 6946).trans s6
  have s8 : ink x k 62208 27784=1 := (even x k 31104 13892).trans s7
  have s9 : ink x k 124416 55568=1 := (even x k 62208 27784).trans s8
  have s10 : ink x k 82944 37045=1 := (odd x k 41472 18522).trans s9
  have s11 : ink x k 165888 74090=1 := (even x k 82944 37045).trans s10
  have s12 : ink x k 110592 49393=1 := (odd x k 55296 24696).trans s11
  have s13 : ink x k 221184 98786=1 := (even x k 110592 49393).trans s12
  have s14 : ink x k 147456 65857=1 := (odd x k 73728 32928).trans s13
  have s15 : ink x k 294912 131714=1 := (even x k 147456 65857).trans s14
  have s16 : ink x k 196608 87809=1 := (odd x k 98304 43904).trans s15
  have s18 : ink x k 3072 1372=0 := (even x k 1536 686).trans r
  have s19 : ink x k 6144 2744=0 := (even x k 3072 1372).trans s18
  have s20 : ink x k 12288 5488=0 := (even x k 6144 2744).trans s19
  have s21 : ink x k 24576 10976=0 := (even x k 12288 5488).trans s20
  have s22 : ink x k 49152 21952=0 := (even x k 24576 10976).trans s21
  have s23 : ink x k 98304 43904=0 := (even x k 49152 21952).trans s22
  have s24 : ink x k 65536 29269=0 := (odd x k 32768 14634).trans s23
  have s25 : ink x k 16384 7317=0 := (odd x k 8192 3658).trans s21
  have s27 : ink x k 2304 1028=0 := (odd x k 768 342).symm.trans l
  have s28 : ink x k 1152 514=0 := (even x k 1152 514).symm.trans s27
  have s29 : ink x k 576 257=0 := (even x k 576 257).symm.trans s28
  have s30 : ink x k 864 386=0 := (odd x k 288 128).symm.trans s29
  have s31 : ink x k 1728 772=0 := (even x k 864 386).trans s30
  have s32 : ink x k 3456 1544=0 := (even x k 1728 772).trans s31
  have s33 : ink x k 6912 3088=0 := (even x k 3456 1544).trans s32
  have s34 : ink x k 13824 6176=0 := (even x k 6912 3088).trans s33
  have s35 : ink x k 9216 4117=0 := (odd x k 4608 2058).trans s34
  have s36 : ink x k 18432 8234=0 := (even x k 9216 4117).trans s35
  have s37 : ink x k 12288 5489=0 := (odd x k 6144 2744).trans s36
  have s38 : ink x k 8192 3659=0 := (odd x k 4096 1829).trans s37
  have s39 : ink x k 16384 7318=0 := (even x k 8192 3659).trans s38
  have s40 : ink x k 32768 14635=0 := IslandRules.mid (rule x k 1536 685 16384 7317 no (by decide +kernel)) s25 s39
  have s41 : ink x k 65536 29270=0 := (even x k 32768 14635).trans s40
  have s42 : ink x k 131072 58539=0 := IslandRules.mid (rule x k 1536 685 65536 29269 no (by decide +kernel)) s24 s41
  have s43 : ink x k 196608 87809=0 := (odd x k 65536 29269).symm.trans s42
  exact (by decide : 1≠0) (s16.symm.trans s43)
private theorem row1536_1197 (k : Nat) (h : Island (1536*k+1197)) : Route (1536*k+1197) := by
  apply Classical.byContradiction
  intro no
  let x := 1536*k+1197
  obtain ⟨l,r,m⟩ := IslandTenBase.seed k 1536 1197 h
  have s1 : ink x k 4608 3593=1 := (odd x k 1536 1197).symm.trans m
  have s2 : ink x k 6912 5390=1 := (odd x k 2304 1796).symm.trans s1
  have s3 : ink x k 13824 10780=1 := (even x k 6912 5390).trans s2
  have s4 : ink x k 27648 21560=1 := (even x k 13824 10780).trans s3
  have s5 : ink x k 55296 43120=1 := (even x k 27648 21560).trans s4
  have s6 : ink x k 110592 86240=1 := (even x k 55296 43120).trans s5
  have s7 : ink x k 73728 57493=1 := (odd x k 36864 28746).trans s6
  have s8 : ink x k 147456 114986=1 := (even x k 73728 57493).trans s7
  have s9 : ink x k 98304 76657=1 := (odd x k 49152 38328).trans s8
  have s10 : ink x k 196608 153314=1 := (even x k 98304 76657).trans s9
  have s11 : ink x k 131072 102209=1 := (odd x k 65536 51104).trans s10
  have s13 : ink x k 3072 2396=0 := (even x k 1536 1198).trans r
  have s14 : ink x k 2048 1597=0 := (odd x k 1024 798).trans s13
  have s15 : ink x k 4096 3194=0 := (even x k 2048 1597).trans s14
  have s16 : ink x k 8192 6388=0 := (even x k 4096 3194).trans s15
  have s17 : ink x k 16384 12776=0 := (even x k 8192 6388).trans s16
  have s18 : ink x k 32768 25552=0 := (even x k 16384 12776).trans s17
  have s19 : ink x k 65536 51104=0 := (even x k 32768 25552).trans s18
  have s20 : ink x k 65536 51105=1 := IslandRules.right (rule x k 1536 1197 65536 51104 no (by decide +kernel)) s11 s19 (by decide)
  have s21 : ink x k 98304 76658=1 := (odd x k 32768 25552).symm.trans s20
  have s22 : ink x k 49152 38329=1 := (even x k 49152 38329).symm.trans s21
  have s23 : ink x k 73728 57494=1 := (odd x k 24576 19164).symm.trans s22
  have s24 : ink x k 36864 28747=1 := (even x k 36864 28747).symm.trans s23
  have s25 : ink x k 55296 43121=1 := (odd x k 18432 14373).symm.trans s24
  have s26 : ink x k 82944 64682=1 := (odd x k 27648 21560).symm.trans s25
  have s27 : ink x k 41472 32341=1 := (even x k 41472 32341).symm.trans s26
  have s28 : ink x k 62208 48512=1 := (odd x k 20736 16170).symm.trans s27
  have s29 : ink x k 31104 24256=1 := (even x k 31104 24256).symm.trans s28
  have s30 : ink x k 15552 12128=1 := (even x k 15552 12128).symm.trans s29
  have s31 : ink x k 7776 6064=1 := (even x k 7776 6064).symm.trans s30
  have s32 : ink x k 3888 3032=1 := (even x k 3888 3032).symm.trans s31
  have s33 : ink x k 1944 1516=1 := (even x k 1944 1516).symm.trans s32
  have s35 : ink x k 3072 2394=0 := (even x k 1536 1197).trans l
  have s36 : ink x k 6144 4788=0 := (even x k 3072 2394).trans s35
  have s37 : ink x k 12288 9576=0 := (even x k 6144 4788).trans s36
  have s38 : ink x k 24576 19152=0 := (even x k 12288 9576).trans s37
  have s39 : ink x k 49152 38304=0 := (even x k 24576 19152).trans s38
  have s40 : ink x k 768 599=0 := (even x k 768 599).symm.trans r
  have s41 : ink x k 512 399=0 := (odd x k 256 199).trans s40
  have s42 : ink x k 1024 798=0 := (even x k 512 399).trans s41
  have s43 : ink x k 2048 1596=0 := (even x k 1024 798).trans s42
  have s44 : ink x k 4096 3192=0 := (even x k 2048 1596).trans s43
  have s45 : ink x k 8192 6384=0 := (even x k 4096 3192).trans s44
  have s46 : ink x k 2304 1796=0 := (odd x k 768 598).symm.trans l
  have s47 : ink x k 4608 3592=0 := (even x k 2304 1796).trans s46
  have s48 : ink x k 9216 7184=0 := (even x k 4608 3592).trans s47
  have s49 : ink x k 6144 4789=0 := (odd x k 3072 2394).trans s48
  have s50 : ink x k 12288 9578=0 := (even x k 6144 4789).trans s49
  have s51 : ink x k 8192 6385=0 := (odd x k 4096 3192).trans s50
  have s52 : ink x k 16384 12769=0 := IslandRules.mid (rule x k 1536 1197 8192 6384 no (by decide +kernel)) s45 s51
  have s53 : ink x k 24576 19154=0 := (odd x k 8192 6384).symm.trans s52
  have s54 : ink x k 12288 9577=0 := (even x k 12288 9577).symm.trans s53
  have s55 : ink x k 24576 19153=0 := IslandRules.mid (rule x k 1536 1197 12288 9576 no (by decide +kernel)) s37 s54
  have s56 : ink x k 49152 38305=0 := IslandRules.mid (rule x k 1536 1197 24576 19152 no (by decide +kernel)) s38 s55
  have s57 : ink x k 98304 76609=0 := IslandRules.mid (rule x k 1536 1197 49152 38304 no (by decide +kernel)) s39 s56
  have s58 : ink x k 147456 114914=0 := (odd x k 49152 38304).symm.trans s57
  have s59 : ink x k 73728 57457=0 := (even x k 73728 57457).symm.trans s58
  have s60 : ink x k 110592 86186=0 := (odd x k 36864 28728).symm.trans s59
  have s61 : ink x k 55296 43093=0 := (even x k 55296 43093).symm.trans s60
  have s62 : ink x k 82944 64640=0 := (odd x k 27648 21546).symm.trans s61
  have s63 : ink x k 41472 32320=0 := (even x k 41472 32320).symm.trans s62
  have s64 : ink x k 20736 16160=0 := (even x k 20736 16160).symm.trans s63
  have s65 : ink x k 10368 8080=0 := (even x k 10368 8080).symm.trans s64
  have s66 : ink x k 5184 4040=0 := (even x k 5184 4040).symm.trans s65
  have s67 : ink x k 2592 2020=0 := (even x k 2592 2020).symm.trans s66
  have s68 : ink x k 1296 1010=0 := (even x k 1296 1010).symm.trans s67
  have s69 : ink x k 648 505=0 := (even x k 648 505).symm.trans s68
  have s70 : ink x k 972 758=0 := (odd x k 324 252).symm.trans s69
  have s71 : ink x k 1944 1516=0 := (even x k 972 758).trans s70
  exact (by decide : 1≠0) (s33.symm.trans s71)
private theorem row1536_301 (k : Nat) (h : Island (1536*k+301)) : Route (1536*k+301) := by
  apply Classical.byContradiction
  intro no
  let x := 1536*k+301
  obtain ⟨l,r,m⟩ := IslandTenBase.seed k 1536 301 h
  have s1 : ink x k 4608 905=1 := (odd x k 1536 301).symm.trans m
  have s2 : ink x k 6912 1358=1 := (odd x k 2304 452).symm.trans s1
  have s3 : ink x k 3456 679=1 := (even x k 3456 679).symm.trans s2
  have s4 : ink x k 5184 1019=1 := (odd x k 1728 339).symm.trans s3
  have s5 : ink x k 7776 1529=1 := (odd x k 2592 509).symm.trans s4
  have s6 : ink x k 15552 3058=1 := (even x k 7776 1529).trans s5
  have s7 : ink x k 31104 6116=1 := (even x k 15552 3058).trans s6
  have s8 : ink x k 62208 12232=1 := (even x k 31104 6116).trans s7
  have s9 : ink x k 124416 24464=1 := (even x k 62208 12232).trans s8
  have s10 : ink x k 82944 16309=1 := (odd x k 41472 8154).trans s9
  have s11 : ink x k 165888 32618=1 := (even x k 82944 16309).trans s10
  have s12 : ink x k 110592 21745=1 := (odd x k 55296 10872).trans s11
  have s13 : ink x k 221184 43490=1 := (even x k 110592 21745).trans s12
  have s14 : ink x k 147456 28993=1 := (odd x k 73728 14496).trans s13
  have s15 : ink x k 294912 57986=1 := (even x k 147456 28993).trans s14
  have s16 : ink x k 196608 38657=1 := (odd x k 98304 19328).trans s15
  have s18 : ink x k 3072 604=0 := (even x k 1536 302).trans r
  have s19 : ink x k 6144 1208=0 := (even x k 3072 604).trans s18
  have s20 : ink x k 12288 2416=0 := (even x k 6144 1208).trans s19
  have s21 : ink x k 24576 4832=0 := (even x k 12288 2416).trans s20
  have s22 : ink x k 49152 9664=0 := (even x k 24576 4832).trans s21
  have s23 : ink x k 98304 19328=0 := (even x k 49152 9664).trans s22
  have s24 : ink x k 65536 12885=0 := (odd x k 32768 6442).trans s23
  have s25 : ink x k 16384 3221=0 := (odd x k 8192 1610).trans s21
  have s27 : ink x k 2304 452=0 := (odd x k 768 150).symm.trans l
  have s28 : ink x k 1152 226=0 := (even x k 1152 226).symm.trans s27
  have s29 : ink x k 576 113=0 := (even x k 576 113).symm.trans s28
  have s30 : ink x k 864 170=0 := (odd x k 288 56).symm.trans s29
  have s31 : ink x k 1728 340=0 := (even x k 864 170).trans s30
  have s32 : ink x k 3456 680=0 := (even x k 1728 340).trans s31
  have s33 : ink x k 6912 1360=0 := (even x k 3456 680).trans s32
  have s34 : ink x k 13824 2720=0 := (even x k 6912 1360).trans s33
  have s35 : ink x k 9216 1813=0 := (odd x k 4608 906).trans s34
  have s36 : ink x k 18432 3626=0 := (even x k 9216 1813).trans s35
  have s37 : ink x k 12288 2417=0 := (odd x k 6144 1208).trans s36
  have s38 : ink x k 8192 1611=0 := (odd x k 4096 805).trans s37
  have s39 : ink x k 16384 3222=0 := (even x k 8192 1611).trans s38
  have s40 : ink x k 32768 6443=0 := IslandRules.mid (rule x k 1536 301 16384 3221 no (by decide +kernel)) s25 s39
  have s41 : ink x k 65536 12886=0 := (even x k 32768 6443).trans s40
  have s42 : ink x k 131072 25771=0 := IslandRules.mid (rule x k 1536 301 65536 12885 no (by decide +kernel)) s24 s41
  have s43 : ink x k 196608 38657=0 := (odd x k 65536 12885).symm.trans s42
  exact (by decide : 1≠0) (s16.symm.trans s43)
private theorem row1536_813 (k : Nat) (h : Island (1536*k+813)) : Route (1536*k+813) := by
  apply Classical.byContradiction
  intro no
  let x := 1536*k+813
  obtain ⟨l,r,m⟩ := IslandTenBase.seed k 1536 813 h
  have s1 : ink x k 4608 2441=1 := (odd x k 1536 813).symm.trans m
  have s2 : ink x k 6912 3662=1 := (odd x k 2304 1220).symm.trans s1
  have s3 : ink x k 13824 7324=1 := (even x k 6912 3662).trans s2
  have s4 : ink x k 27648 14648=1 := (even x k 13824 7324).trans s3
  have s5 : ink x k 55296 29296=1 := (even x k 27648 14648).trans s4
  have s6 : ink x k 110592 58592=1 := (even x k 55296 29296).trans s5
  have s7 : ink x k 73728 39061=1 := (odd x k 36864 19530).trans s6
  have s8 : ink x k 147456 78122=1 := (even x k 73728 39061).trans s7
  have s9 : ink x k 98304 52081=1 := (odd x k 49152 26040).trans s8
  have s10 : ink x k 196608 104162=1 := (even x k 98304 52081).trans s9
  have s11 : ink x k 131072 69441=1 := (odd x k 65536 34720).trans s10
  have s13 : ink x k 3072 1628=0 := (even x k 1536 814).trans r
  have s14 : ink x k 2048 1085=0 := (odd x k 1024 542).trans s13
  have s15 : ink x k 4096 2170=0 := (even x k 2048 1085).trans s14
  have s16 : ink x k 8192 4340=0 := (even x k 4096 2170).trans s15
  have s17 : ink x k 16384 8680=0 := (even x k 8192 4340).trans s16
  have s18 : ink x k 32768 17360=0 := (even x k 16384 8680).trans s17
  have s19 : ink x k 65536 34720=0 := (even x k 32768 17360).trans s18
  have s20 : ink x k 65536 34721=1 := IslandRules.right (rule x k 1536 813 65536 34720 no (by decide +kernel)) s11 s19 (by decide)
  have s21 : ink x k 98304 52082=1 := (odd x k 32768 17360).symm.trans s20
  have s22 : ink x k 49152 26041=1 := (even x k 49152 26041).symm.trans s21
  have s23 : ink x k 73728 39062=1 := (odd x k 24576 13020).symm.trans s22
  have s24 : ink x k 36864 19531=1 := (even x k 36864 19531).symm.trans s23
  have s25 : ink x k 55296 29297=1 := (odd x k 18432 9765).symm.trans s24
  have s26 : ink x k 82944 43946=1 := (odd x k 27648 14648).symm.trans s25
  have s27 : ink x k 41472 21973=1 := (even x k 41472 21973).symm.trans s26
  have s28 : ink x k 62208 32960=1 := (odd x k 20736 10986).symm.trans s27
  have s29 : ink x k 31104 16480=1 := (even x k 31104 16480).symm.trans s28
  have s30 : ink x k 15552 8240=1 := (even x k 15552 8240).symm.trans s29
  have s31 : ink x k 7776 4120=1 := (even x k 7776 4120).symm.trans s30
  have s32 : ink x k 3888 2060=1 := (even x k 3888 2060).symm.trans s31
  have s33 : ink x k 1944 1030=1 := (even x k 1944 1030).symm.trans s32
  have s35 : ink x k 3072 1626=0 := (even x k 1536 813).trans l
  have s36 : ink x k 6144 3252=0 := (even x k 3072 1626).trans s35
  have s37 : ink x k 12288 6504=0 := (even x k 6144 3252).trans s36
  have s38 : ink x k 24576 13008=0 := (even x k 12288 6504).trans s37
  have s39 : ink x k 49152 26016=0 := (even x k 24576 13008).trans s38
  have s40 : ink x k 768 407=0 := (even x k 768 407).symm.trans r
  have s41 : ink x k 512 271=0 := (odd x k 256 135).trans s40
  have s42 : ink x k 1024 542=0 := (even x k 512 271).trans s41
  have s43 : ink x k 2048 1084=0 := (even x k 1024 542).trans s42
  have s44 : ink x k 4096 2168=0 := (even x k 2048 1084).trans s43
  have s45 : ink x k 8192 4336=0 := (even x k 4096 2168).trans s44
  have s46 : ink x k 2304 1220=0 := (odd x k 768 406).symm.trans l
  have s47 : ink x k 4608 2440=0 := (even x k 2304 1220).trans s46
  have s48 : ink x k 9216 4880=0 := (even x k 4608 2440).trans s47
  have s49 : ink x k 6144 3253=0 := (odd x k 3072 1626).trans s48
  have s50 : ink x k 12288 6506=0 := (even x k 6144 3253).trans s49
  have s51 : ink x k 8192 4337=0 := (odd x k 4096 2168).trans s50
  have s52 : ink x k 16384 8673=0 := IslandRules.mid (rule x k 1536 813 8192 4336 no (by decide +kernel)) s45 s51
  have s53 : ink x k 24576 13010=0 := (odd x k 8192 4336).symm.trans s52
  have s54 : ink x k 12288 6505=0 := (even x k 12288 6505).symm.trans s53
  have s55 : ink x k 24576 13009=0 := IslandRules.mid (rule x k 1536 813 12288 6504 no (by decide +kernel)) s37 s54
  have s56 : ink x k 49152 26017=0 := IslandRules.mid (rule x k 1536 813 24576 13008 no (by decide +kernel)) s38 s55
  have s57 : ink x k 98304 52033=0 := IslandRules.mid (rule x k 1536 813 49152 26016 no (by decide +kernel)) s39 s56
  have s58 : ink x k 147456 78050=0 := (odd x k 49152 26016).symm.trans s57
  have s59 : ink x k 73728 39025=0 := (even x k 73728 39025).symm.trans s58
  have s60 : ink x k 110592 58538=0 := (odd x k 36864 19512).symm.trans s59
  have s61 : ink x k 55296 29269=0 := (even x k 55296 29269).symm.trans s60
  have s62 : ink x k 82944 43904=0 := (odd x k 27648 14634).symm.trans s61
  have s63 : ink x k 41472 21952=0 := (even x k 41472 21952).symm.trans s62
  have s64 : ink x k 20736 10976=0 := (even x k 20736 10976).symm.trans s63
  have s65 : ink x k 10368 5488=0 := (even x k 10368 5488).symm.trans s64
  have s66 : ink x k 5184 2744=0 := (even x k 5184 2744).symm.trans s65
  have s67 : ink x k 2592 1372=0 := (even x k 2592 1372).symm.trans s66
  have s68 : ink x k 1296 686=0 := (even x k 1296 686).symm.trans s67
  have s69 : ink x k 648 343=0 := (even x k 648 343).symm.trans s68
  have s70 : ink x k 972 515=0 := (odd x k 324 171).symm.trans s69
  have s71 : ink x k 1944 1030=0 := (even x k 972 515).trans s70
  exact (by decide : 1≠0) (s33.symm.trans s71)
private theorem row1536_1325 (k : Nat) (h : Island (1536*k+1325)) : Route (1536*k+1325) := by
  apply Classical.byContradiction
  intro no
  let x := 1536*k+1325
  obtain ⟨l,r,m⟩ := IslandTenBase.seed k 1536 1325 h
  have s1 : ink x k 2048 1767=1 := (odd x k 1024 883).trans m
  have s3 : ink x k 1024 883=0 := (odd x k 512 441).trans l
  have s4 : ink x k 1024 884=1 := IslandRules.right (rule x k 1536 1325 1024 883 no (by decide +kernel)) s1 s3 (by decide)
  have s5 : ink x k 2048 1768=1 := (even x k 1024 884).trans s4
  have s6 : ink x k 4096 3535=1 := IslandRules.mid (rule x k 1536 1325 2048 1767 no (by decide +kernel)) s1 s5
  have s7 : ink x k 8192 7070=1 := (even x k 4096 3535).trans s6
  have s8 : ink x k 4096 3536=1 := (even x k 2048 1768).trans s5
  have s9 : ink x k 8192 7071=1 := IslandRules.mid (rule x k 1536 1325 4096 3535 no (by decide +kernel)) s6 s8
  have s10 : ink x k 16384 14141=1 := IslandRules.mid (rule x k 1536 1325 8192 7070 no (by decide +kernel)) s7 s9
  have s11 : ink x k 16384 14142=1 := (even x k 8192 7071).trans s9
  have s12 : ink x k 32768 28283=1 := IslandRules.mid (rule x k 1536 1325 16384 14141 no (by decide +kernel)) s10 s11
  have s13 : ink x k 49152 42425=1 := (odd x k 16384 14141).symm.trans s12
  have s14 : ink x k 73728 63638=1 := (odd x k 24576 21212).symm.trans s13
  have s15 : ink x k 36864 31819=1 := (even x k 36864 31819).symm.trans s14
  have s16 : ink x k 55296 47729=1 := (odd x k 18432 15909).symm.trans s15
  have s17 : ink x k 82944 71594=1 := (odd x k 27648 23864).symm.trans s16
  have s18 : ink x k 41472 35797=1 := (even x k 41472 35797).symm.trans s17
  have s19 : ink x k 62208 53696=1 := (odd x k 20736 17898).symm.trans s18
  have s20 : ink x k 31104 26848=1 := (even x k 31104 26848).symm.trans s19
  have s21 : ink x k 15552 13424=1 := (even x k 15552 13424).symm.trans s20
  have s22 : ink x k 7776 6712=1 := (even x k 7776 6712).symm.trans s21
  have s23 : ink x k 3888 3356=1 := (even x k 3888 3356).symm.trans s22
  have s24 : ink x k 1944 1678=1 := (even x k 1944 1678).symm.trans s23
  have s25 : ink x k 972 839=1 := (even x k 972 839).symm.trans s24
  have s26 : ink x k 1458 1259=1 := (odd x k 486 419).symm.trans s25
  have s27 : ink x k 2916 2518=1 := (even x k 1458 1259).trans s26
  have s28 : ink x k 5832 5036=1 := (even x k 2916 2518).trans s27
  have s29 : ink x k 11664 10072=1 := (even x k 5832 5036).trans s28
  have s30 : ink x k 2304 1988=0 := (odd x k 768 662).symm.trans l
  have s31 : ink x k 1152 994=0 := (even x k 1152 994).symm.trans s30
  have s32 : ink x k 576 497=0 := (even x k 576 497).symm.trans s31
  have s33 : ink x k 864 746=0 := (odd x k 288 248).symm.trans s32
  have s34 : ink x k 1728 1492=0 := (even x k 864 746).trans s33
  have s35 : ink x k 3456 2984=0 := (even x k 1728 1492).trans s34
  have s36 : ink x k 6912 5968=0 := (even x k 3456 2984).trans s35
  have s37 : ink x k 13824 11936=0 := (even x k 6912 5968).trans s36
  have s38 : ink x k 9216 7957=0 := (odd x k 4608 3978).trans s37
  have s39 : ink x k 18432 15914=0 := (even x k 9216 7957).trans s38
  have s40 : ink x k 12288 10609=0 := (odd x k 6144 5304).trans s39
  have s41 : ink x k 24576 21218=0 := (even x k 12288 10609).trans s40
  have s42 : ink x k 16384 14145=0 := (odd x k 8192 7072).trans s41
  have s43 : ink x k 8192 7072=1 := (even x k 4096 3536).trans s8
  have s44 : ink x k 8192 7073=0 := IslandRules.right (rule x k 1536 1325 8192 7072 no (by decide +kernel)) s42 s43 (by decide)
  have s45 : ink x k 12288 10610=0 := (odd x k 4096 3536).symm.trans s44
  have s46 : ink x k 6144 5305=0 := (even x k 6144 5305).symm.trans s45
  have s47 : ink x k 9216 7958=0 := (odd x k 3072 2652).symm.trans s46
  have s48 : ink x k 18432 15915=0 := IslandRules.mid (rule x k 1536 1325 9216 7957 no (by decide +kernel)) s38 s47
  have s49 : ink x k 27648 23873=0 := (odd x k 9216 7957).symm.trans s48
  have s50 : ink x k 41472 35810=0 := (odd x k 13824 11936).symm.trans s49
  have s51 : ink x k 20736 17905=0 := (even x k 20736 17905).symm.trans s50
  have s52 : ink x k 31104 26858=0 := (odd x k 10368 8952).symm.trans s51
  have s53 : ink x k 15552 13429=0 := (even x k 15552 13429).symm.trans s52
  have s54 : ink x k 23328 20144=0 := (odd x k 7776 6714).symm.trans s53
  have s55 : ink x k 11664 10072=0 := (even x k 11664 10072).symm.trans s54
  exact (by decide : 1≠0) (s29.symm.trans s55)
private theorem row1536_365 (k : Nat) (h : Island (1536*k+365)) : Route (1536*k+365) := by
  apply Classical.byContradiction
  intro no
  let x := 1536*k+365
  obtain ⟨l,r,m⟩ := IslandTenBase.seed k 1536 365 h
  have s1 : ink x k 4608 1097=1 := (odd x k 1536 365).symm.trans m
  have s2 : ink x k 6912 1646=1 := (odd x k 2304 548).symm.trans s1
  have s3 : ink x k 3456 823=1 := (even x k 3456 823).symm.trans s2
  have s4 : ink x k 5184 1235=1 := (odd x k 1728 411).symm.trans s3
  have s5 : ink x k 7776 1853=1 := (odd x k 2592 617).symm.trans s4
  have s6 : ink x k 11664 2780=1 := (odd x k 3888 926).symm.trans s5
  have s7 : ink x k 5832 1390=1 := (even x k 5832 1390).symm.trans s6
  have s8 : ink x k 2916 695=1 := (even x k 2916 695).symm.trans s7
  have s9 : ink x k 4374 1043=1 := (odd x k 1458 347).symm.trans s8
  have s10 : ink x k 8748 2086=1 := (even x k 4374 1043).trans s9
  have s11 : ink x k 17496 4172=1 := (even x k 8748 2086).trans s10
  have s12 : ink x k 34992 8344=1 := (even x k 17496 4172).trans s11
  have s13 : ink x k 69984 16688=1 := (even x k 34992 8344).trans s12
  have s14 : ink x k 46656 11125=1 := (odd x k 23328 5562).trans s13
  have s15 : ink x k 93312 22250=1 := (even x k 46656 11125).trans s14
  have s16 : ink x k 62208 14833=1 := (odd x k 31104 7416).trans s15
  have s17 : ink x k 124416 29666=1 := (even x k 62208 14833).trans s16
  have s18 : ink x k 82944 19777=1 := (odd x k 41472 9888).trans s17
  have s19 : ink x k 165888 39554=1 := (even x k 82944 19777).trans s18
  have s21 : ink x k 2304 548=0 := (odd x k 768 182).symm.trans l
  have s22 : ink x k 1152 274=0 := (even x k 1152 274).symm.trans s21
  have s23 : ink x k 576 137=0 := (even x k 576 137).symm.trans s22
  have s24 : ink x k 864 206=0 := (odd x k 288 68).symm.trans s23
  have s25 : ink x k 1728 412=0 := (even x k 864 206).trans s24
  have s26 : ink x k 3456 824=0 := (even x k 1728 412).trans s25
  have s27 : ink x k 6912 1648=0 := (even x k 3456 824).trans s26
  have s28 : ink x k 13824 3296=0 := (even x k 6912 1648).trans s27
  have s29 : ink x k 27648 6592=0 := (even x k 13824 3296).trans s28
  have s30 : ink x k 55296 13184=0 := (even x k 27648 6592).trans s29
  have s31 : ink x k 36864 8789=0 := (odd x k 18432 4394).trans s30
  have s32 : ink x k 24576 5859=0 := (odd x k 12288 2929).trans s31
  have s33 : ink x k 9216 2197=0 := (odd x k 4608 1098).trans s28
  have s34 : ink x k 18432 4394=0 := (even x k 9216 2197).trans s33
  have s35 : ink x k 12288 2929=0 := (odd x k 6144 1464).trans s34
  have s36 : ink x k 24576 5858=0 := (even x k 12288 2929).trans s35
  have s37 : ink x k 16384 3905=0 := (odd x k 8192 1952).trans s36
  have s38 : ink x k 2048 487=1 := (odd x k 1024 243).trans m
  have s39 : ink x k 1024 243=0 := (odd x k 512 121).trans l
  have s40 : ink x k 1024 244=1 := IslandRules.right (rule x k 1536 365 1024 243 no (by decide +kernel)) s38 s39 (by decide)
  have s41 : ink x k 2048 488=1 := (even x k 1024 244).trans s40
  have s42 : ink x k 4096 976=1 := (even x k 2048 488).trans s41
  have s43 : ink x k 8192 1952=1 := (even x k 4096 976).trans s42
  have s44 : ink x k 8192 1953=0 := IslandRules.right (rule x k 1536 365 8192 1952 no (by decide +kernel)) s37 s43 (by decide)
  have s45 : ink x k 12288 2930=0 := (odd x k 4096 976).symm.trans s44
  have s46 : ink x k 24576 5860=0 := (even x k 12288 2930).trans s45
  have s47 : ink x k 49152 11719=0 := IslandRules.mid (rule x k 1536 365 24576 5859 no (by decide +kernel)) s32 s46
  have s48 : ink x k 73728 17579=0 := (odd x k 24576 5859).symm.trans s47
  have s49 : ink x k 110592 26369=0 := (odd x k 36864 8789).symm.trans s48
  have s50 : ink x k 165888 39554=0 := (odd x k 55296 13184).symm.trans s49
  exact (by decide : 1≠0) (s19.symm.trans s50)
private theorem row1536_877 (k : Nat) (h : Island (1536*k+877)) : Route (1536*k+877) := by
  apply Classical.byContradiction
  intro no
  let x := 1536*k+877
  obtain ⟨l,r,m⟩ := IslandTenBase.seed k 1536 877 h
  have s1 : ink x k 4608 2633=1 := (odd x k 1536 877).symm.trans m
  have s2 : ink x k 6912 3950=1 := (odd x k 2304 1316).symm.trans s1
  have s3 : ink x k 3456 1975=1 := (even x k 3456 1975).symm.trans s2
  have s4 : ink x k 5184 2963=1 := (odd x k 1728 987).symm.trans s3
  have s5 : ink x k 7776 4445=1 := (odd x k 2592 1481).symm.trans s4
  have s6 : ink x k 15552 8890=1 := (even x k 7776 4445).trans s5
  have s7 : ink x k 31104 17780=1 := (even x k 15552 8890).trans s6
  have s8 : ink x k 62208 35560=1 := (even x k 31104 17780).trans s7
  have s9 : ink x k 124416 71120=1 := (even x k 62208 35560).trans s8
  have s10 : ink x k 82944 47413=1 := (odd x k 41472 23706).trans s9
  have s11 : ink x k 165888 94826=1 := (even x k 82944 47413).trans s10
  have s12 : ink x k 110592 63217=1 := (odd x k 55296 31608).trans s11
  have s13 : ink x k 221184 126434=1 := (even x k 110592 63217).trans s12
  have s14 : ink x k 147456 84289=1 := (odd x k 73728 42144).trans s13
  have s15 : ink x k 294912 168578=1 := (even x k 147456 84289).trans s14
  have s16 : ink x k 196608 112385=1 := (odd x k 98304 56192).trans s15
  have s18 : ink x k 3072 1756=0 := (even x k 1536 878).trans r
  have s19 : ink x k 6144 3512=0 := (even x k 3072 1756).trans s18
  have s20 : ink x k 12288 7024=0 := (even x k 6144 3512).trans s19
  have s21 : ink x k 24576 14048=0 := (even x k 12288 7024).trans s20
  have s22 : ink x k 49152 28096=0 := (even x k 24576 14048).trans s21
  have s23 : ink x k 98304 56192=0 := (even x k 49152 28096).trans s22
  have s24 : ink x k 65536 37461=0 := (odd x k 32768 18730).trans s23
  have s25 : ink x k 16384 9365=0 := (odd x k 8192 4682).trans s21
  have s27 : ink x k 2304 1316=0 := (odd x k 768 438).symm.trans l
  have s28 : ink x k 1152 658=0 := (even x k 1152 658).symm.trans s27
  have s29 : ink x k 576 329=0 := (even x k 576 329).symm.trans s28
  have s30 : ink x k 864 494=0 := (odd x k 288 164).symm.trans s29
  have s31 : ink x k 1728 988=0 := (even x k 864 494).trans s30
  have s32 : ink x k 3456 1976=0 := (even x k 1728 988).trans s31
  have s33 : ink x k 6912 3952=0 := (even x k 3456 1976).trans s32
  have s34 : ink x k 13824 7904=0 := (even x k 6912 3952).trans s33
  have s35 : ink x k 9216 5269=0 := (odd x k 4608 2634).trans s34
  have s36 : ink x k 18432 10538=0 := (even x k 9216 5269).trans s35
  have s37 : ink x k 12288 7025=0 := (odd x k 6144 3512).trans s36
  have s38 : ink x k 8192 4683=0 := (odd x k 4096 2341).trans s37
  have s39 : ink x k 16384 9366=0 := (even x k 8192 4683).trans s38
  have s40 : ink x k 32768 18731=0 := IslandRules.mid (rule x k 1536 877 16384 9365 no (by decide +kernel)) s25 s39
  have s41 : ink x k 65536 37462=0 := (even x k 32768 18731).trans s40
  have s42 : ink x k 131072 74923=0 := IslandRules.mid (rule x k 1536 877 65536 37461 no (by decide +kernel)) s24 s41
  have s43 : ink x k 196608 112385=0 := (odd x k 65536 37461).symm.trans s42
  exact (by decide : 1≠0) (s16.symm.trans s43)
private theorem row1536_1389 (k : Nat) (h : Island (1536*k+1389)) : Route (1536*k+1389) := by
  apply Classical.byContradiction
  intro no
  let x := 1536*k+1389
  obtain ⟨l,r,m⟩ := IslandTenBase.seed k 1536 1389 h
  have s1 : ink x k 4608 4169=1 := (odd x k 1536 1389).symm.trans m
  have s2 : ink x k 6912 6254=1 := (odd x k 2304 2084).symm.trans s1
  have s3 : ink x k 3456 3127=1 := (even x k 3456 3127).symm.trans s2
  have s4 : ink x k 5184 4691=1 := (odd x k 1728 1563).symm.trans s3
  have s5 : ink x k 7776 7037=1 := (odd x k 2592 2345).symm.trans s4
  have s6 : ink x k 15552 14074=1 := (even x k 7776 7037).trans s5
  have s7 : ink x k 31104 28148=1 := (even x k 15552 14074).trans s6
  have s8 : ink x k 62208 56296=1 := (even x k 31104 28148).trans s7
  have s9 : ink x k 124416 112592=1 := (even x k 62208 56296).trans s8
  have s10 : ink x k 82944 75061=1 := (odd x k 41472 37530).trans s9
  have s11 : ink x k 165888 150122=1 := (even x k 82944 75061).trans s10
  have s12 : ink x k 110592 100081=1 := (odd x k 55296 50040).trans s11
  have s13 : ink x k 221184 200162=1 := (even x k 110592 100081).trans s12
  have s14 : ink x k 147456 133441=1 := (odd x k 73728 66720).trans s13
  have s15 : ink x k 294912 266882=1 := (even x k 147456 133441).trans s14
  have s16 : ink x k 196608 177921=1 := (odd x k 98304 88960).trans s15
  have s18 : ink x k 3072 2780=0 := (even x k 1536 1390).trans r
  have s19 : ink x k 6144 5560=0 := (even x k 3072 2780).trans s18
  have s20 : ink x k 12288 11120=0 := (even x k 6144 5560).trans s19
  have s21 : ink x k 24576 22240=0 := (even x k 12288 11120).trans s20
  have s22 : ink x k 49152 44480=0 := (even x k 24576 22240).trans s21
  have s23 : ink x k 98304 88960=0 := (even x k 49152 44480).trans s22
  have s24 : ink x k 98304 88961=1 := IslandRules.right (rule x k 1536 1389 98304 88960 no (by decide +kernel)) s16 s23 (by decide)
  have s25 : ink x k 49152 44481=1 := IslandRules.right (rule x k 1536 1389 49152 44480 no (by decide +kernel)) s24 s22 (by decide)
  have s26 : ink x k 24576 22241=1 := IslandRules.right (rule x k 1536 1389 24576 22240 no (by decide +kernel)) s25 s21 (by decide)
  have s27 : ink x k 16384 14827=1 := (odd x k 8192 7413).trans s26
  have s28 : ink x k 8192 7413=0 := (odd x k 4096 3706).trans s20
  have s29 : ink x k 8192 7414=1 := IslandRules.right (rule x k 1536 1389 8192 7413 no (by decide +kernel)) s27 s28 (by decide)
  have s30 : ink x k 4096 3707=1 := (even x k 4096 3707).symm.trans s29
  have s31 : ink x k 6144 5561=1 := (odd x k 2048 1853).symm.trans s30
  have s32 : ink x k 9216 8342=1 := (odd x k 3072 2780).symm.trans s31
  have s33 : ink x k 4608 4171=1 := (even x k 4608 4171).symm.trans s32
  have s34 : ink x k 6912 6257=1 := (odd x k 2304 2085).symm.trans s33
  have s35 : ink x k 10368 9386=1 := (odd x k 3456 3128).symm.trans s34
  have s36 : ink x k 5184 4693=1 := (even x k 5184 4693).symm.trans s35
  have s37 : ink x k 7776 7040=1 := (odd x k 2592 2346).symm.trans s36
  have s39 : ink x k 3072 2778=0 := (even x k 1536 1389).trans l
  have s40 : ink x k 6144 5556=0 := (even x k 3072 2778).trans s39
  have s41 : ink x k 12288 11112=0 := (even x k 6144 5556).trans s40
  have s42 : ink x k 24576 22224=0 := (even x k 12288 11112).trans s41
  have s43 : ink x k 49152 44448=0 := (even x k 24576 22224).trans s42
  have s44 : ink x k 768 695=0 := (even x k 768 695).symm.trans r
  have s45 : ink x k 512 463=0 := (odd x k 256 231).trans s44
  have s46 : ink x k 1024 926=0 := (even x k 512 463).trans s45
  have s47 : ink x k 2048 1852=0 := (even x k 1024 926).trans s46
  have s48 : ink x k 4096 3704=0 := (even x k 2048 1852).trans s47
  have s49 : ink x k 8192 7408=0 := (even x k 4096 3704).trans s48
  have s50 : ink x k 2304 2084=0 := (odd x k 768 694).symm.trans l
  have s51 : ink x k 4608 4168=0 := (even x k 2304 2084).trans s50
  have s52 : ink x k 9216 8336=0 := (even x k 4608 4168).trans s51
  have s53 : ink x k 6144 5557=0 := (odd x k 3072 2778).trans s52
  have s54 : ink x k 12288 11114=0 := (even x k 6144 5557).trans s53
  have s55 : ink x k 8192 7409=0 := (odd x k 4096 3704).trans s54
  have s56 : ink x k 16384 14817=0 := IslandRules.mid (rule x k 1536 1389 8192 7408 no (by decide +kernel)) s49 s55
  have s57 : ink x k 24576 22226=0 := (odd x k 8192 7408).symm.trans s56
  have s58 : ink x k 12288 11113=0 := (even x k 12288 11113).symm.trans s57
  have s59 : ink x k 24576 22225=0 := IslandRules.mid (rule x k 1536 1389 12288 11112 no (by decide +kernel)) s41 s58
  have s60 : ink x k 49152 44449=0 := IslandRules.mid (rule x k 1536 1389 24576 22224 no (by decide +kernel)) s42 s59
  have s61 : ink x k 98304 88897=0 := IslandRules.mid (rule x k 1536 1389 49152 44448 no (by decide +kernel)) s43 s60
  have s62 : ink x k 147456 133346=0 := (odd x k 49152 44448).symm.trans s61
  have s63 : ink x k 73728 66673=0 := (even x k 73728 66673).symm.trans s62
  have s64 : ink x k 110592 100010=0 := (odd x k 36864 33336).symm.trans s63
  have s65 : ink x k 55296 50005=0 := (even x k 55296 50005).symm.trans s64
  have s66 : ink x k 82944 75008=0 := (odd x k 27648 25002).symm.trans s65
  have s67 : ink x k 41472 37504=0 := (even x k 41472 37504).symm.trans s66
  have s68 : ink x k 20736 18752=0 := (even x k 20736 18752).symm.trans s67
  have s69 : ink x k 10368 9376=0 := (even x k 10368 9376).symm.trans s68
  have s70 : ink x k 5184 4688=0 := (even x k 5184 4688).symm.trans s69
  have s71 : ink x k 2592 2344=0 := (even x k 2592 2344).symm.trans s70
  have s72 : ink x k 1296 1172=0 := (even x k 1296 1172).symm.trans s71
  have s73 : ink x k 648 586=0 := (even x k 648 586).symm.trans s72
  have s74 : ink x k 324 293=0 := (even x k 324 293).symm.trans s73
  have s75 : ink x k 486 440=0 := (odd x k 162 146).symm.trans s74
  have s76 : ink x k 972 880=0 := (even x k 486 440).trans s75
  have s77 : ink x k 1944 1760=0 := (even x k 972 880).trans s76
  have s78 : ink x k 3888 3520=0 := (even x k 1944 1760).trans s77
  have s79 : ink x k 7776 7040=0 := (even x k 3888 3520).trans s78
  exact (by decide : 1≠0) (s37.symm.trans s79)
theorem route {x : Nat} (p : Clean x) (h : x%512∈short) : Route x := by
  have q := p.1
  simp only [short,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · rw [show x=512*(x/512)+29 by omega] at q ⊢; exact row512_29 _ q
  · have : x%1536=45 ∨ x%1536=557 ∨ x%1536=1069 := by omega
    rcases this with u|u|u
    · rw [show x=1536*(x/1536)+45 by omega] at q ⊢; exact row1536_45 _ q
    · rw [show x=1536*(x/1536)+557 by omega] at q ⊢; exact row1536_557 _ q
    · rw [show x=1536*(x/1536)+1069 by omega] at q ⊢; exact row1536_1069 _ q
  · rw [show x=512*(x/512)+49 by omega] at q ⊢; exact row512_49 _ q
  · rw [show x=512*(x/512)+65 by omega] at q ⊢; exact row512_65 _ q
  · rw [show x=512*(x/512)+99 by omega] at q ⊢; exact row512_99 _ q
  · have : x%1536=109 ∨ x%1536=621 ∨ x%1536=1133 := by omega
    rcases this with u|u|u
    · rw [show x=1536*(x/1536)+109 by omega] at q ⊢; exact row1536_109 _ q
    · rw [show x=1536*(x/1536)+621 by omega] at q ⊢; exact row1536_621 _ q
    · rw [show x=1536*(x/1536)+1133 by omega] at q ⊢; exact row1536_1133 _ q
  · rw [show x=512*(x/512)+125 by omega] at q ⊢; exact row512_125 _ q
  · rw [show x=512*(x/512)+145 by omega] at q ⊢; exact row512_145 _ q
  · rw [show x=512*(x/512)+157 by omega] at q ⊢; exact row512_157 _ q
  · have : x%1536=173 ∨ x%1536=685 ∨ x%1536=1197 := by omega
    rcases this with u|u|u
    · rw [show x=1536*(x/1536)+173 by omega] at q ⊢; exact row1536_173 _ q
    · rw [show x=1536*(x/1536)+685 by omega] at q ⊢; exact row1536_685 _ q
    · rw [show x=1536*(x/1536)+1197 by omega] at q ⊢; exact row1536_1197 _ q
  · rw [show x=512*(x/512)+177 by omega] at q ⊢; exact row512_177 _ q
  · rw [show x=512*(x/512)+189 by omega] at q ⊢; exact row512_189 _ q
  · rw [show x=512*(x/512)+209 by omega] at q ⊢; exact row512_209 _ q
  · rw [show x=512*(x/512)+237 by omega] at q ⊢; exact row512_237 _ q
  · rw [show x=512*(x/512)+285 by omega] at q ⊢; exact row512_285 _ q
  · rw [show x=512*(x/512)+291 by omega] at q ⊢; exact row512_291 _ q
  · have : x%1536=301 ∨ x%1536=813 ∨ x%1536=1325 := by omega
    rcases this with u|u|u
    · rw [show x=1536*(x/1536)+301 by omega] at q ⊢; exact row1536_301 _ q
    · rw [show x=1536*(x/1536)+813 by omega] at q ⊢; exact row1536_813 _ q
    · rw [show x=1536*(x/1536)+1325 by omega] at q ⊢; exact row1536_1325 _ q
  · rw [show x=512*(x/512)+305 by omega] at q ⊢; exact row512_305 _ q
  · rw [show x=512*(x/512)+355 by omega] at q ⊢; exact row512_355 _ q
  · have : x%1536=365 ∨ x%1536=877 ∨ x%1536=1389 := by omega
    rcases this with u|u|u
    · rw [show x=1536*(x/1536)+365 by omega] at q ⊢; exact row1536_365 _ q
    · rw [show x=1536*(x/1536)+877 by omega] at q ⊢; exact row1536_877 _ q
    · rw [show x=1536*(x/1536)+1389 by omega] at q ⊢; exact row1536_1389 _ q
  · rw [show x=512*(x/512)+368 by omega] at q ⊢; exact row512_368 _ q
  · rw [show x=512*(x/512)+401 by omega] at q ⊢; exact row512_401 _ q
  · rw [show x=512*(x/512)+413 by omega] at q ⊢; exact row512_413 _ q
  · rw [show x=512*(x/512)+429 by omega] at q ⊢; exact row512_429 _ q
  · rw [show x=512*(x/512)+433 by omega] at q ⊢; exact row512_433 _ q
  · rw [show x=512*(x/512)+445 by omega] at q ⊢; exact row512_445 _ q
  · rw [show x=512*(x/512)+493 by omega] at q ⊢; exact row512_493 _ q
#print axioms route
end IslandTenBase
