-- Lean 4.19 / 4.30-rc2. Generated finite deductions, no native_decide.
import IslandRules
namespace IslandCert
open IslandRules OrbitBirth
private theorem row4 (k : Nat) (h : Island (288*k+4)) : Reach k := by
  apply Classical.byContradiction
  intro no
  let x := 288*k+4
  obtain ⟨l,r,m⟩ := seed k 4 h
  have s1 : ink x k 864 14=1 := (odd x k 288 4).symm.trans m
  have s2 : ink x k 432 7=1 := (even x k 432 7).symm.trans s1
  have s3 : ink x k 648 11=1 := (odd x k 216 3).symm.trans s2
  have s4 : ink x k 972 17=1 := (odd x k 324 5).symm.trans s3
  have s5 : ink x k 1944 34=1 := (even x k 972 17).trans s4
  have s6 : ink x k 3888 68=1 := (even x k 1944 34).trans s5
  have s7 : ink x k 7776 136=1 := (even x k 3888 68).trans s6
  have s8 : ink x k 15552 272=1 := (even x k 7776 136).trans s7
  have s9 : ink x k 10368 181=1 := (odd x k 5184 90).trans s8
  have s10 : ink x k 20736 362=1 := (even x k 10368 181).trans s9
  have s11 : ink x k 13824 241=1 := (odd x k 6912 120).trans s10
  have s12 : ink x k 27648 482=1 := (even x k 13824 241).trans s11
  have s13 : ink x k 18432 321=1 := (odd x k 9216 160).trans s12
  have s15 : ink x k 576 10=0 := (even x k 288 5).trans r
  have s16 : ink x k 1152 20=0 := (even x k 576 10).trans s15
  have s17 : ink x k 2304 40=0 := (even x k 1152 20).trans s16
  have s18 : ink x k 4608 80=0 := (even x k 2304 40).trans s17
  have s19 : ink x k 9216 160=0 := (even x k 4608 80).trans s18
  have s20 : ink x k 9216 161=1 := IslandRules.right (law x k 9216 160 no (by decide)) s13 s19 (by decide)
  have s21 : ink x k 6144 107=1 := (odd x k 3072 53).trans s20
  have s22 : ink x k 3072 53=0 := (odd x k 1536 26).trans s18
  have s23 : ink x k 2048 35=0 := (odd x k 1024 17).trans s22
  have s24 : ink x k 768 13=0 := (odd x k 384 6).trans s16
  have s25 : ink x k 1536 26=0 := (even x k 768 13).trans s24
  have s26 : ink x k 1024 17=0 := (odd x k 512 8).trans s25
  have s27 : ink x k 1728 28=1 := (even x k 864 14).trans s1
  have s28 : ink x k 3456 56=1 := (even x k 1728 28).trans s27
  have s29 : ink x k 2304 37=1 := (odd x k 1152 18).trans s28
  have s30 : ink x k 4608 74=1 := (even x k 2304 37).trans s29
  have s31 : ink x k 3072 49=1 := (odd x k 1536 24).trans s30
  have s32 : ink x k 192 3=0 := (odd x k 96 1).trans r
  have s33 : ink x k 384 6=0 := (even x k 192 3).trans s32
  have s34 : ink x k 768 12=0 := (even x k 384 6).trans s33
  have s35 : ink x k 1536 24=0 := (even x k 768 12).trans s34
  have s36 : ink x k 1536 25=1 := IslandRules.right (law x k 1536 24 no (by decide)) s31 s35 (by decide)
  have s37 : ink x k 3072 50=1 := (even x k 1536 25).trans s36
  have s38 : ink x k 2048 33=1 := (odd x k 1024 16).trans s37
  have s39 : ink x k 1024 16=1 := IslandRules.left (law x k 1024 16 no (by decide)) s38 s26 (by decide)
  have s40 : ink x k 512 8=1 := (even x k 512 8).symm.trans s39
  have s41 : ink x k 512 9=0 := IslandRules.right (law x k 512 8 no (by decide)) s26 s40 (by decide)
  have s42 : ink x k 1024 18=0 := (even x k 512 9).trans s41
  have s43 : ink x k 2048 36=0 := (even x k 1024 18).trans s42
  have s44 : ink x k 4096 71=0 := IslandRules.mid (law x k 2048 35 no (by decide)) s23 s43
  have s45 : ink x k 6144 107=0 := (odd x k 2048 35).symm.trans s44
  exact (by decide : 1≠0) (s21.symm.trans s45)
private theorem row5 (k : Nat) (h : Island (288*k+5)) : Reach k := by
  apply Classical.byContradiction
  intro no
  let x := 288*k+5
  obtain ⟨l,r,m⟩ := seed k 5 h
  have s1 : ink x k 384 7=1 := (odd x k 192 3).trans m
  have s3 : ink x k 192 3=0 := (odd x k 96 1).trans l
  have s4 : ink x k 192 4=1 := IslandRules.right (law x k 192 3 no (by decide)) s1 s3 (by decide)
  have s5 : ink x k 96 2=1 := (even x k 96 2).symm.trans s4
  have s6 : ink x k 64 1=1 := (odd x k 32 0).trans s5
  have s7 : ink x k 128 2=1 := (even x k 64 1).trans s6
  have s8 : ink x k 256 4=1 := (even x k 128 2).trans s7
  have s9 : ink x k 576 10=0 := (even x k 288 5).trans l
  have s10 : ink x k 1152 20=0 := (even x k 576 10).trans s9
  have s11 : ink x k 768 13=0 := (odd x k 384 6).trans s10
  have s12 : ink x k 1536 26=0 := (even x k 768 13).trans s11
  have s13 : ink x k 1024 17=0 := (odd x k 512 8).trans s12
  have s14 : ink x k 768 14=1 := (even x k 384 7).trans s1
  have s15 : ink x k 512 9=1 := (odd x k 256 4).trans s14
  have s16 : ink x k 512 8=0 := IslandRules.left (law x k 512 8 no (by decide)) s13 s15 (by decide)
  have s17 : ink x k 256 4=0 := (even x k 256 4).symm.trans s16
  exact (by decide : 1≠0) (s8.symm.trans s17)
private theorem row12 (k : Nat) (h : Island (288*k+12)) : Reach k := by
  apply Classical.byContradiction
  intro no
  let x := 288*k+12
  obtain ⟨l,r,m⟩ := seed k 12 h
  have s1 : ink x k 864 38=1 := (odd x k 288 12).symm.trans m
  have s2 : ink x k 432 19=1 := (even x k 432 19).symm.trans s1
  have s3 : ink x k 648 29=1 := (odd x k 216 9).symm.trans s2
  have s4 : ink x k 1296 58=1 := (even x k 648 29).trans s3
  have s5 : ink x k 2592 116=1 := (even x k 1296 58).trans s4
  have s6 : ink x k 1728 77=1 := (odd x k 864 38).trans s5
  have s7 : ink x k 3456 154=1 := (even x k 1728 77).trans s6
  have s8 : ink x k 6912 308=1 := (even x k 3456 154).trans s7
  have s9 : ink x k 4608 205=1 := (odd x k 2304 102).trans s8
  have s10 : ink x k 9216 410=1 := (even x k 4608 205).trans s9
  have s12 : ink x k 576 26=0 := (even x k 288 13).trans r
  have s13 : ink x k 384 17=0 := (odd x k 192 8).trans s12
  have s14 : ink x k 768 34=0 := (even x k 384 17).trans s13
  have s15 : ink x k 1536 68=0 := (even x k 768 34).trans s14
  have s16 : ink x k 3072 136=0 := (even x k 1536 68).trans s15
  have s17 : ink x k 1024 45=0 := (odd x k 512 22).trans s15
  have s18 : ink x k 432 20=0 := (odd x k 144 6).symm.trans r
  have s19 : ink x k 864 40=0 := (even x k 432 20).trans s18
  have s20 : ink x k 1728 80=0 := (even x k 864 40).trans s19
  have s21 : ink x k 1152 53=0 := (odd x k 576 26).trans s20
  have s22 : ink x k 768 35=0 := (odd x k 384 17).trans s21
  have s23 : ink x k 512 23=0 := (odd x k 256 11).trans s22
  have s24 : ink x k 1024 46=0 := (even x k 512 23).trans s23
  have s25 : ink x k 2048 91=0 := IslandRules.mid (law x k 1024 45 no (by decide)) s17 s24
  have s26 : ink x k 3072 137=0 := (odd x k 1024 45).symm.trans s25
  have s27 : ink x k 6144 273=0 := IslandRules.mid (law x k 3072 136 no (by decide)) s16 s26
  have s28 : ink x k 9216 410=0 := (odd x k 3072 136).symm.trans s27
  exact (by decide : 1≠0) (s10.symm.trans s28)
private theorem row20 (k : Nat) (h : Island (288*k+20)) : Reach k := by
  apply Classical.byContradiction
  intro no
  let x := 288*k+20
  obtain ⟨l,r,m⟩ := seed k 20 h
  have s1 : ink x k 864 62=1 := (odd x k 288 20).symm.trans m
  have s2 : ink x k 432 31=1 := (even x k 432 31).symm.trans s1
  have s3 : ink x k 648 47=1 := (odd x k 216 15).symm.trans s2
  have s4 : ink x k 972 71=1 := (odd x k 324 23).symm.trans s3
  have s5 : ink x k 1944 142=1 := (even x k 972 71).trans s4
  have s6 : ink x k 3888 284=1 := (even x k 1944 142).trans s5
  have s7 : ink x k 7776 568=1 := (even x k 3888 284).trans s6
  have s8 : ink x k 15552 1136=1 := (even x k 7776 568).trans s7
  have s9 : ink x k 10368 757=1 := (odd x k 5184 378).trans s8
  have s10 : ink x k 20736 1514=1 := (even x k 10368 757).trans s9
  have s11 : ink x k 13824 1009=1 := (odd x k 6912 504).trans s10
  have s12 : ink x k 27648 2018=1 := (even x k 13824 1009).trans s11
  have s13 : ink x k 18432 1345=1 := (odd x k 9216 672).trans s12
  have s15 : ink x k 576 42=0 := (even x k 288 21).trans r
  have s16 : ink x k 1152 84=0 := (even x k 576 42).trans s15
  have s17 : ink x k 2304 168=0 := (even x k 1152 84).trans s16
  have s18 : ink x k 4608 336=0 := (even x k 2304 168).trans s17
  have s19 : ink x k 9216 672=0 := (even x k 4608 336).trans s18
  have s20 : ink x k 9216 673=1 := IslandRules.right (law x k 9216 672 no (by decide)) s13 s19 (by decide)
  have s21 : ink x k 4608 337=1 := IslandRules.right (law x k 4608 336 no (by decide)) s20 s18 (by decide)
  have s22 : ink x k 2304 169=1 := IslandRules.right (law x k 2304 168 no (by decide)) s21 s17 (by decide)
  have s23 : ink x k 3456 254=1 := (odd x k 1152 84).symm.trans s22
  have s24 : ink x k 1728 127=1 := (even x k 1728 127).symm.trans s23
  have s25 : ink x k 2592 191=1 := (odd x k 864 63).symm.trans s24
  have s26 : ink x k 432 32=0 := (odd x k 144 10).symm.trans r
  have s27 : ink x k 864 64=0 := (even x k 432 32).trans s26
  have s28 : ink x k 1728 128=0 := (even x k 864 64).trans s27
  have s29 : ink x k 1152 85=0 := (odd x k 576 42).trans s28
  have s30 : ink x k 2304 170=0 := (even x k 1152 85).trans s29
  have s31 : ink x k 1536 113=0 := (odd x k 768 56).trans s30
  have s32 : ink x k 3072 226=0 := (even x k 1536 113).trans s31
  have s33 : ink x k 6144 452=0 := (even x k 3072 226).trans s32
  have s34 : ink x k 12288 904=0 := (even x k 6144 452).trans s33
  have s35 : ink x k 4096 301=0 := (odd x k 2048 150).trans s33
  have s36 : ink x k 3456 256=0 := (even x k 1728 128).trans s28
  have s37 : ink x k 6912 512=0 := (even x k 3456 256).trans s36
  have s38 : ink x k 4608 341=0 := (odd x k 2304 170).trans s37
  have s39 : ink x k 3072 227=0 := (odd x k 1536 113).trans s38
  have s40 : ink x k 2048 151=0 := (odd x k 1024 75).trans s39
  have s41 : ink x k 4096 302=0 := (even x k 2048 151).trans s40
  have s42 : ink x k 8192 603=0 := IslandRules.mid (law x k 4096 301 no (by decide)) s35 s41
  have s43 : ink x k 12288 905=0 := (odd x k 4096 301).symm.trans s42
  have s44 : ink x k 24576 1809=0 := IslandRules.mid (law x k 12288 904 no (by decide)) s34 s43
  have s45 : ink x k 36864 2714=0 := (odd x k 12288 904).symm.trans s44
  have s46 : ink x k 18432 1357=0 := (even x k 18432 1357).symm.trans s45
  have s47 : ink x k 27648 2036=0 := (odd x k 9216 678).symm.trans s46
  have s48 : ink x k 13824 1018=0 := (even x k 13824 1018).symm.trans s47
  have s49 : ink x k 6912 509=0 := (even x k 6912 509).symm.trans s48
  have s50 : ink x k 10368 764=0 := (odd x k 3456 254).symm.trans s49
  have s51 : ink x k 5184 382=0 := (even x k 5184 382).symm.trans s50
  have s52 : ink x k 2592 191=0 := (even x k 2592 191).symm.trans s51
  exact (by decide : 1≠0) (s25.symm.trans s52)
private theorem row28 (k : Nat) (h : Island (288*k+28)) : Reach k := by
  apply Classical.byContradiction
  intro no
  let x := 288*k+28
  obtain ⟨l,r,m⟩ := seed k 28 h
  have s1 : ink x k 576 58=0 := (even x k 288 29).trans r
  have s2 : ink x k 1152 116=0 := (even x k 576 58).trans s1
  have s3 : ink x k 2304 232=0 := (even x k 1152 116).trans s2
  have s4 : ink x k 4608 464=0 := (even x k 2304 232).trans s3
  have s5 : ink x k 9216 928=0 := (even x k 4608 464).trans s4
  have s6 : ink x k 18432 1856=0 := (even x k 9216 928).trans s5
  have s7 : ink x k 12288 1237=0 := (odd x k 6144 618).trans s6
  have s8 : ink x k 24576 2474=0 := (even x k 12288 1237).trans s7
  have s9 : ink x k 16384 1649=0 := (odd x k 8192 824).trans s8
  have s11 : ink x k 864 86=1 := (odd x k 288 28).symm.trans m
  have s12 : ink x k 432 43=1 := (even x k 432 43).symm.trans s11
  have s13 : ink x k 648 65=1 := (odd x k 216 21).symm.trans s12
  have s14 : ink x k 972 98=1 := (odd x k 324 32).symm.trans s13
  have s15 : ink x k 1944 196=1 := (even x k 972 98).trans s14
  have s16 : ink x k 3888 392=1 := (even x k 1944 196).trans s15
  have s17 : ink x k 7776 784=1 := (even x k 3888 392).trans s16
  have s18 : ink x k 15552 1568=1 := (even x k 7776 784).trans s17
  have s19 : ink x k 10368 1045=1 := (odd x k 5184 522).trans s18
  have s20 : ink x k 20736 2090=1 := (even x k 10368 1045).trans s19
  have s21 : ink x k 13824 1393=1 := (odd x k 6912 696).trans s20
  have s22 : ink x k 27648 2786=1 := (even x k 13824 1393).trans s21
  have s23 : ink x k 18432 1857=1 := (odd x k 9216 928).trans s22
  have s24 : ink x k 9216 929=1 := IslandRules.right (law x k 9216 928 no (by decide)) s23 s5 (by decide)
  have s25 : ink x k 6144 619=1 := (odd x k 3072 309).trans s24
  have s26 : ink x k 12288 1238=1 := (even x k 6144 619).trans s25
  have s27 : ink x k 8192 825=1 := (odd x k 4096 412).trans s26
  have s28 : ink x k 8192 824=0 := IslandRules.left (law x k 8192 824 no (by decide)) s9 s27 (by decide)
  have s29 : ink x k 4096 412=0 := (even x k 4096 412).symm.trans s28
  have s30 : ink x k 1296 130=1 := (even x k 648 65).trans s13
  have s31 : ink x k 2592 260=1 := (even x k 1296 130).trans s30
  have s32 : ink x k 5184 520=1 := (even x k 2592 260).trans s31
  have s33 : ink x k 10368 1040=1 := (even x k 5184 520).trans s32
  have s34 : ink x k 20736 2080=1 := (even x k 10368 1040).trans s33
  have s35 : ink x k 41472 4160=1 := (even x k 20736 2080).trans s34
  have s36 : ink x k 27648 2773=1 := (odd x k 13824 1386).trans s35
  have s37 : ink x k 55296 5546=1 := (even x k 27648 2773).trans s36
  have s38 : ink x k 36864 3697=1 := (odd x k 18432 1848).trans s37
  have s39 : ink x k 73728 7394=1 := (even x k 36864 3697).trans s38
  have s40 : ink x k 49152 4929=1 := (odd x k 24576 2464).trans s39
  have s41 : ink x k 768 77=0 := (odd x k 384 38).trans s2
  have s42 : ink x k 1536 154=0 := (even x k 768 77).trans s41
  have s43 : ink x k 3072 308=0 := (even x k 1536 154).trans s42
  have s44 : ink x k 6144 616=0 := (even x k 3072 308).trans s43
  have s45 : ink x k 12288 1232=0 := (even x k 6144 616).trans s44
  have s46 : ink x k 24576 2464=0 := (even x k 12288 1232).trans s45
  have s47 : ink x k 24576 2465=1 := IslandRules.right (law x k 24576 2464 no (by decide)) s40 s46 (by decide)
  have s48 : ink x k 12288 1233=1 := IslandRules.right (law x k 12288 1232 no (by decide)) s47 s45 (by decide)
  have s49 : ink x k 6144 617=1 := IslandRules.right (law x k 6144 616 no (by decide)) s48 s44 (by decide)
  have s50 : ink x k 4096 411=1 := (odd x k 2048 205).trans s49
  have s51 : ink x k 2048 205=0 := (odd x k 1024 102).trans s43
  have s52 : ink x k 2048 206=1 := IslandRules.right (law x k 2048 205 no (by decide)) s50 s51 (by decide)
  have s53 : ink x k 4096 412=1 := (even x k 2048 206).trans s52
  exact (by decide : 0≠1) (s29.symm.trans s53)
private theorem row36 (k : Nat) (h : Island (288*k+36)) : Reach k := by
  apply Classical.byContradiction
  intro no
  let x := 288*k+36
  obtain ⟨l,r,m⟩ := seed k 36 h
  have s1 : ink x k 1152 146=1 := (even x k 576 73).trans m
  have s2 : ink x k 768 97=1 := (odd x k 384 48).trans s1
  have s4 : ink x k 576 74=0 := (even x k 288 37).trans r
  have s5 : ink x k 384 49=0 := (odd x k 192 24).trans s4
  have s6 : ink x k 384 48=1 := IslandRules.left (law x k 384 48 no (by decide)) s2 s5 (by decide)
  have s7 : ink x k 192 24=1 := (even x k 192 24).symm.trans s6
  have s8 : ink x k 96 12=1 := (even x k 96 12).symm.trans s7
  have s9 : ink x k 48 6=1 := (even x k 48 6).symm.trans s8
  have s10 : ink x k 24 3=1 := (even x k 24 3).symm.trans s9
  have s11 : ink x k 36 5=1 := (odd x k 12 1).symm.trans s10
  have s12 : ink x k 72 10=1 := (even x k 36 5).trans s11
  have s13 : ink x k 144 20=1 := (even x k 72 10).trans s12
  have s14 : ink x k 768 98=0 := (even x k 384 49).trans s5
  have s15 : ink x k 512 65=0 := (odd x k 256 32).trans s14
  have s16 : ink x k 1536 194=1 := (even x k 768 97).trans s2
  have s17 : ink x k 1024 129=1 := (odd x k 512 64).trans s16
  have s18 : ink x k 512 64=1 := IslandRules.left (law x k 512 64 no (by decide)) s17 s15 (by decide)
  have s19 : ink x k 256 32=1 := (even x k 256 32).symm.trans s18
  have s20 : ink x k 256 33=0 := IslandRules.right (law x k 256 32 no (by decide)) s15 s19 (by decide)
  have s21 : ink x k 128 16=1 := (even x k 128 16).symm.trans s19
  have s22 : ink x k 128 17=0 := IslandRules.right (law x k 128 16 no (by decide)) s20 s21 (by decide)
  have s23 : ink x k 192 26=0 := (odd x k 64 8).symm.trans s22
  have s24 : ink x k 96 13=0 := (even x k 96 13).symm.trans s23
  have s25 : ink x k 144 20=0 := (odd x k 48 6).symm.trans s24
  exact (by decide : 1≠0) (s13.symm.trans s25)
private theorem row37 (k : Nat) (h : Island (288*k+37)) : Reach k := by
  apply Classical.byContradiction
  intro no
  let x := 288*k+37
  obtain ⟨l,r,m⟩ := seed k 37 h
  have s1 : ink x k 576 74=0 := (even x k 288 37).trans l
  have s2 : ink x k 384 49=0 := (odd x k 192 24).trans s1
  have s4 : ink x k 192 25=0 := (odd x k 96 12).trans r
  have s5 : ink x k 384 50=0 := (even x k 192 25).trans s4
  have s6 : ink x k 768 99=0 := IslandRules.mid (law x k 384 49 no (by decide)) s2 s5
  have s7 : ink x k 768 100=0 := (even x k 384 50).trans s5
  have s8 : ink x k 1536 199=0 := IslandRules.mid (law x k 768 99 no (by decide)) s6 s7
  have s9 : ink x k 2304 299=0 := (odd x k 768 99).symm.trans s8
  have s10 : ink x k 3456 449=0 := (odd x k 1152 149).symm.trans s9
  have s11 : ink x k 5184 674=0 := (odd x k 1728 224).symm.trans s10
  have s12 : ink x k 2592 337=0 := (even x k 2592 337).symm.trans s11
  have s13 : ink x k 3888 506=0 := (odd x k 1296 168).symm.trans s12
  have s14 : ink x k 1944 253=0 := (even x k 1944 253).symm.trans s13
  have s15 : ink x k 2916 380=0 := (odd x k 972 126).symm.trans s14
  have s16 : ink x k 5832 760=0 := (even x k 2916 380).trans s15
  have s17 : ink x k 11664 1520=0 := (even x k 5832 760).trans s16
  have s18 : ink x k 7776 1013=0 := (odd x k 3888 506).trans s17
  have s19 : ink x k 15552 2026=0 := (even x k 7776 1013).trans s18
  have s20 : ink x k 31104 4052=0 := (even x k 15552 2026).trans s19
  have s21 : ink x k 20736 2701=0 := (odd x k 10368 1350).trans s20
  have s22 : ink x k 41472 5402=0 := (even x k 20736 2701).trans s21
  have s23 : ink x k 27648 3601=0 := (odd x k 13824 1800).trans s22
  have s24 : ink x k 55296 7202=0 := (even x k 27648 3601).trans s23
  have s25 : ink x k 36864 4801=0 := (odd x k 18432 2400).trans s24
  have s27 : ink x k 1152 150=1 := (even x k 576 75).trans m
  have s28 : ink x k 2304 300=1 := (even x k 1152 150).trans s27
  have s29 : ink x k 4608 600=1 := (even x k 2304 300).trans s28
  have s30 : ink x k 9216 1200=1 := (even x k 4608 600).trans s29
  have s31 : ink x k 18432 2400=1 := (even x k 9216 1200).trans s30
  have s32 : ink x k 18432 2401=0 := IslandRules.right (law x k 18432 2400 no (by decide)) s25 s31 (by decide)
  have s33 : ink x k 9216 1201=0 := IslandRules.right (law x k 9216 1200 no (by decide)) s32 s30 (by decide)
  have s34 : ink x k 864 113=1 := (odd x k 288 37).symm.trans m
  have s35 : ink x k 1728 226=1 := (even x k 864 113).trans s34
  have s36 : ink x k 3456 452=1 := (even x k 1728 226).trans s35
  have s37 : ink x k 2304 301=1 := (odd x k 1152 150).trans s36
  have s38 : ink x k 4608 602=1 := (even x k 2304 301).trans s37
  have s39 : ink x k 3072 401=1 := (odd x k 1536 200).trans s38
  have s40 : ink x k 6144 802=1 := (even x k 3072 401).trans s39
  have s41 : ink x k 12288 1604=1 := (even x k 6144 802).trans s40
  have s42 : ink x k 24576 3208=1 := (even x k 12288 1604).trans s41
  have s43 : ink x k 8192 1069=1 := (odd x k 4096 534).trans s41
  have s44 : ink x k 6912 904=1 := (even x k 3456 452).trans s36
  have s45 : ink x k 13824 1808=1 := (even x k 6912 904).trans s44
  have s46 : ink x k 9216 1205=1 := (odd x k 4608 602).trans s45
  have s47 : ink x k 6144 803=1 := (odd x k 3072 401).trans s46
  have s48 : ink x k 4096 535=1 := (odd x k 2048 267).trans s47
  have s49 : ink x k 8192 1070=1 := (even x k 4096 535).trans s48
  have s50 : ink x k 16384 2139=1 := IslandRules.mid (law x k 8192 1069 no (by decide)) s43 s49
  have s51 : ink x k 24576 3209=1 := (odd x k 8192 1069).symm.trans s50
  have s52 : ink x k 49152 6417=1 := IslandRules.mid (law x k 24576 3208 no (by decide)) s42 s51
  have s53 : ink x k 73728 9626=1 := (odd x k 24576 3208).symm.trans s52
  have s54 : ink x k 36864 4813=1 := (even x k 36864 4813).symm.trans s53
  have s55 : ink x k 55296 7220=1 := (odd x k 18432 2406).symm.trans s54
  have s56 : ink x k 27648 3610=1 := (even x k 27648 3610).symm.trans s55
  have s57 : ink x k 13824 1805=1 := (even x k 13824 1805).symm.trans s56
  have s58 : ink x k 20736 2708=1 := (odd x k 6912 902).symm.trans s57
  have s59 : ink x k 10368 1354=1 := (even x k 10368 1354).symm.trans s58
  have s60 : ink x k 5184 677=1 := (even x k 5184 677).symm.trans s59
  have s61 : ink x k 3456 451=1 := (odd x k 1728 225).trans s60
  have s62 : ink x k 6912 902=1 := (even x k 3456 451).trans s61
  have s63 : ink x k 4608 601=1 := (odd x k 2304 300).trans s62
  have s64 : ink x k 9216 1201=1 := IslandRules.mid (law x k 4608 600 no (by decide)) s29 s63
  exact (by decide : 0≠1) (s33.symm.trans s64)
private theorem row44 (k : Nat) (h : Island (288*k+44)) : Reach k := by
  apply Classical.byContradiction
  intro no
  let x := 288*k+44
  obtain ⟨l,r,m⟩ := seed k 44 h
  have s1 : ink x k 432 68=0 := (odd x k 144 22).symm.trans r
  have s2 : ink x k 864 136=0 := (even x k 432 68).trans s1
  have s3 : ink x k 1728 272=0 := (even x k 864 136).trans s2
  have s4 : ink x k 1152 181=0 := (odd x k 576 90).trans s3
  have s5 : ink x k 2304 362=0 := (even x k 1152 181).trans s4
  have s6 : ink x k 1536 241=0 := (odd x k 768 120).trans s5
  have s7 : ink x k 3072 482=0 := (even x k 1536 241).trans s6
  have s8 : ink x k 2048 321=0 := (odd x k 1024 160).trans s7
  have s10 : ink x k 384 59=1 := (odd x k 192 29).trans m
  have s11 : ink x k 256 39=1 := (odd x k 128 19).trans s10
  have s13 : ink x k 192 29=0 := (odd x k 96 14).trans l
  have s14 : ink x k 128 19=0 := (odd x k 64 9).trans s13
  have s15 : ink x k 128 20=1 := IslandRules.right (law x k 128 19 no (by decide)) s11 s14 (by decide)
  have s16 : ink x k 256 40=1 := (even x k 128 20).trans s15
  have s17 : ink x k 512 80=1 := (even x k 256 40).trans s16
  have s18 : ink x k 1024 160=1 := (even x k 512 80).trans s17
  have s19 : ink x k 1024 161=0 := IslandRules.right (law x k 1024 160 no (by decide)) s8 s18 (by decide)
  have s20 : ink x k 192 30=1 := IslandRules.right (law x k 192 29 no (by decide)) s10 s13 (by decide)
  have s21 : ink x k 96 15=1 := (even x k 96 15).symm.trans s20
  have s22 : ink x k 144 23=1 := (odd x k 48 7).symm.trans s21
  have s23 : ink x k 288 46=1 := (even x k 144 23).trans s22
  have s24 : ink x k 576 92=1 := (even x k 288 46).trans s23
  have s25 : ink x k 384 61=1 := (odd x k 192 30).trans s24
  have s26 : ink x k 768 122=1 := (even x k 384 61).trans s25
  have s27 : ink x k 512 81=1 := (odd x k 256 40).trans s26
  have s28 : ink x k 1024 161=1 := IslandRules.mid (law x k 512 80 no (by decide)) s17 s27
  exact (by decide : 0≠1) (s19.symm.trans s28)
private theorem row52 (k : Nat) (h : Island (288*k+52)) : Reach k := by
  apply Classical.byContradiction
  intro no
  let x := 288*k+52
  obtain ⟨l,r,m⟩ := seed k 52 h
  have s1 : ink x k 864 158=1 := (odd x k 288 52).symm.trans m
  have s2 : ink x k 432 79=1 := (even x k 432 79).symm.trans s1
  have s3 : ink x k 648 119=1 := (odd x k 216 39).symm.trans s2
  have s4 : ink x k 972 179=1 := (odd x k 324 59).symm.trans s3
  have s5 : ink x k 1944 358=1 := (even x k 972 179).trans s4
  have s6 : ink x k 3888 716=1 := (even x k 1944 358).trans s5
  have s7 : ink x k 7776 1432=1 := (even x k 3888 716).trans s6
  have s8 : ink x k 15552 2864=1 := (even x k 7776 1432).trans s7
  have s9 : ink x k 10368 1909=1 := (odd x k 5184 954).trans s8
  have s10 : ink x k 20736 3818=1 := (even x k 10368 1909).trans s9
  have s11 : ink x k 13824 2545=1 := (odd x k 6912 1272).trans s10
  have s12 : ink x k 27648 5090=1 := (even x k 13824 2545).trans s11
  have s13 : ink x k 18432 3393=1 := (odd x k 9216 1696).trans s12
  have s15 : ink x k 576 106=0 := (even x k 288 53).trans r
  have s16 : ink x k 1152 212=0 := (even x k 576 106).trans s15
  have s17 : ink x k 2304 424=0 := (even x k 1152 212).trans s16
  have s18 : ink x k 4608 848=0 := (even x k 2304 424).trans s17
  have s19 : ink x k 9216 1696=0 := (even x k 4608 848).trans s18
  have s20 : ink x k 9216 1697=1 := IslandRules.right (law x k 9216 1696 no (by decide)) s13 s19 (by decide)
  have s21 : ink x k 3072 565=0 := (odd x k 1536 282).trans s18
  have s22 : ink x k 6144 1130=0 := (even x k 3072 565).trans s21
  have s23 : ink x k 4096 753=0 := (odd x k 2048 376).trans s22
  have s24 : ink x k 1728 316=1 := (even x k 864 158).trans s1
  have s25 : ink x k 3456 632=1 := (even x k 1728 316).trans s24
  have s26 : ink x k 2304 421=1 := (odd x k 1152 210).trans s25
  have s27 : ink x k 4608 842=1 := (even x k 2304 421).trans s26
  have s28 : ink x k 3072 561=1 := (odd x k 1536 280).trans s27
  have s29 : ink x k 192 35=0 := (odd x k 96 17).trans r
  have s30 : ink x k 384 70=0 := (even x k 192 35).trans s29
  have s31 : ink x k 768 140=0 := (even x k 384 70).trans s30
  have s32 : ink x k 1536 280=0 := (even x k 768 140).trans s31
  have s33 : ink x k 1536 281=1 := IslandRules.right (law x k 1536 280 no (by decide)) s28 s32 (by decide)
  have s34 : ink x k 1024 187=1 := (odd x k 512 93).trans s33
  have s35 : ink x k 512 93=0 := (odd x k 256 46).trans s31
  have s36 : ink x k 512 94=1 := IslandRules.right (law x k 512 93 no (by decide)) s34 s35 (by decide)
  have s37 : ink x k 1024 188=1 := (even x k 512 94).trans s36
  have s38 : ink x k 2048 376=1 := (even x k 1024 188).trans s37
  have s39 : ink x k 2048 377=0 := IslandRules.right (law x k 2048 376 no (by decide)) s23 s38 (by decide)
  have s40 : ink x k 3072 566=0 := (odd x k 1024 188).symm.trans s39
  have s41 : ink x k 6144 1131=0 := IslandRules.mid (law x k 3072 565 no (by decide)) s21 s40
  have s42 : ink x k 9216 1697=0 := (odd x k 3072 565).symm.trans s41
  exact (by decide : 1≠0) (s20.symm.trans s42)
private theorem row60 (k : Nat) (h : Island (288*k+60)) : Reach k := by
  apply Classical.byContradiction
  intro no
  let x := 288*k+60
  obtain ⟨l,r,m⟩ := seed k 60 h
  have s1 : ink x k 864 182=1 := (odd x k 288 60).symm.trans m
  have s2 : ink x k 432 91=1 := (even x k 432 91).symm.trans s1
  have s3 : ink x k 648 137=1 := (odd x k 216 45).symm.trans s2
  have s4 : ink x k 1296 274=1 := (even x k 648 137).trans s3
  have s5 : ink x k 2592 548=1 := (even x k 1296 274).trans s4
  have s6 : ink x k 1728 365=1 := (odd x k 864 182).trans s5
  have s7 : ink x k 3456 730=1 := (even x k 1728 365).trans s6
  have s8 : ink x k 6912 1460=1 := (even x k 3456 730).trans s7
  have s9 : ink x k 4608 973=1 := (odd x k 2304 486).trans s8
  have s10 : ink x k 9216 1946=1 := (even x k 4608 973).trans s9
  have s11 : ink x k 6144 1297=1 := (odd x k 3072 648).trans s10
  have s12 : ink x k 12288 2594=1 := (even x k 6144 1297).trans s11
  have s14 : ink x k 576 122=0 := (even x k 288 61).trans r
  have s15 : ink x k 384 81=0 := (odd x k 192 40).trans s14
  have s16 : ink x k 1152 242=1 := (even x k 576 121).trans m
  have s17 : ink x k 768 161=1 := (odd x k 384 80).trans s16
  have s18 : ink x k 384 80=1 := IslandRules.left (law x k 384 80 no (by decide)) s17 s15 (by decide)
  have s19 : ink x k 192 40=1 := (even x k 192 40).symm.trans s18
  have s20 : ink x k 192 41=0 := IslandRules.right (law x k 192 40 no (by decide)) s15 s19 (by decide)
  have s21 : ink x k 128 27=0 := (odd x k 64 13).trans s20
  have s22 : ink x k 256 54=0 := (even x k 128 27).trans s21
  have s23 : ink x k 512 108=0 := (even x k 256 54).trans s22
  have s24 : ink x k 1024 216=0 := (even x k 512 108).trans s23
  have s25 : ink x k 2048 432=0 := (even x k 1024 216).trans s24
  have s26 : ink x k 4096 864=0 := (even x k 2048 432).trans s25
  have s27 : ink x k 1152 244=0 := (even x k 576 122).trans s14
  have s28 : ink x k 2304 488=0 := (even x k 1152 244).trans s27
  have s29 : ink x k 1536 325=0 := (odd x k 768 162).trans s28
  have s30 : ink x k 3072 650=0 := (even x k 1536 325).trans s29
  have s31 : ink x k 2048 433=0 := (odd x k 1024 216).trans s30
  have s32 : ink x k 4096 865=0 := IslandRules.mid (law x k 2048 432 no (by decide)) s25 s31
  have s33 : ink x k 8192 1729=0 := IslandRules.mid (law x k 4096 864 no (by decide)) s26 s32
  have s34 : ink x k 12288 2594=0 := (odd x k 4096 864).symm.trans s33
  exact (by decide : 1≠0) (s12.symm.trans s34)
private theorem row68 (k : Nat) (h : Island (288*k+68)) : Reach k := by
  apply Classical.byContradiction
  intro no
  let x := 288*k+68
  obtain ⟨l,r,m⟩ := seed k 68 h
  have s1 : ink x k 384 91=1 := (odd x k 192 45).trans m
  have s3 : ink x k 192 45=0 := (odd x k 96 22).trans l
  have s4 : ink x k 192 46=1 := IslandRules.right (law x k 192 45 no (by decide)) s1 s3 (by decide)
  have s5 : ink x k 96 23=1 := (even x k 96 23).symm.trans s4
  have s6 : ink x k 64 15=1 := (odd x k 32 7).trans s5
  have s7 : ink x k 128 30=1 := (even x k 64 15).trans s6
  have s8 : ink x k 256 60=1 := (even x k 128 30).trans s7
  have s9 : ink x k 576 136=0 := (even x k 288 68).trans l
  have s10 : ink x k 1152 272=0 := (even x k 576 136).trans s9
  have s11 : ink x k 768 181=0 := (odd x k 384 90).trans s10
  have s12 : ink x k 1536 362=0 := (even x k 768 181).trans s11
  have s13 : ink x k 1024 241=0 := (odd x k 512 120).trans s12
  have s14 : ink x k 768 182=1 := (even x k 384 91).trans s1
  have s15 : ink x k 512 121=1 := (odd x k 256 60).trans s14
  have s16 : ink x k 512 120=0 := IslandRules.left (law x k 512 120 no (by decide)) s13 s15 (by decide)
  have s17 : ink x k 256 60=0 := (even x k 256 60).symm.trans s16
  exact (by decide : 1≠0) (s8.symm.trans s17)
private theorem row69 (k : Nat) (h : Island (288*k+69)) : Reach k := by
  apply Classical.byContradiction
  intro no
  let x := 288*k+69
  obtain ⟨l,r,m⟩ := seed k 69 h
  have s1 : ink x k 1152 278=1 := (even x k 576 139).trans m
  have s2 : ink x k 768 185=1 := (odd x k 384 92).trans s1
  have s3 : ink x k 512 123=1 := (odd x k 256 61).trans s2
  have s5 : ink x k 144 35=0 := (even x k 144 35).symm.trans r
  have s6 : ink x k 96 23=0 := (odd x k 48 11).trans s5
  have s7 : ink x k 192 46=0 := (even x k 96 23).trans s6
  have s8 : ink x k 384 92=0 := (even x k 192 46).trans s7
  have s9 : ink x k 256 61=0 := (odd x k 128 30).trans s8
  have s10 : ink x k 256 62=1 := IslandRules.right (law x k 256 61 no (by decide)) s3 s9 (by decide)
  have s11 : ink x k 128 31=1 := (even x k 128 31).symm.trans s10
  have s12 : ink x k 192 47=1 := (odd x k 64 15).symm.trans s11
  have s13 : ink x k 384 94=1 := (even x k 192 47).trans s12
  have s14 : ink x k 768 188=1 := (even x k 384 94).trans s13
  have s15 : ink x k 512 125=1 := (odd x k 256 62).trans s14
  have s16 : ink x k 64 15=0 := (odd x k 32 7).trans s6
  have s17 : ink x k 64 16=1 := IslandRules.right (law x k 64 15 no (by decide)) s11 s16 (by decide)
  have s18 : ink x k 128 32=1 := (even x k 64 16).trans s17
  have s19 : ink x k 256 63=1 := IslandRules.mid (law x k 128 31 no (by decide)) s11 s18
  have s20 : ink x k 512 126=1 := (even x k 256 63).trans s19
  have s21 : ink x k 1024 251=1 := IslandRules.mid (law x k 512 125 no (by decide)) s15 s20
  have s22 : ink x k 216 53=0 := (odd x k 72 17).symm.trans s5
  have s23 : ink x k 432 106=0 := (even x k 216 53).trans s22
  have s24 : ink x k 864 212=0 := (even x k 432 106).trans s23
  have s25 : ink x k 1728 424=0 := (even x k 864 212).trans s24
  have s26 : ink x k 3456 848=0 := (even x k 1728 424).trans s25
  have s27 : ink x k 2304 565=0 := (odd x k 1152 282).trans s26
  have s28 : ink x k 4608 1130=0 := (even x k 2304 565).trans s27
  have s29 : ink x k 3072 753=0 := (odd x k 1536 376).trans s28
  have s30 : ink x k 1536 376=1 := (even x k 768 188).trans s14
  have s31 : ink x k 1536 377=0 := IslandRules.right (law x k 1536 376 no (by decide)) s29 s30 (by decide)
  have s32 : ink x k 1024 251=0 := (odd x k 512 125).trans s31
  exact (by decide : 1≠0) (s21.symm.trans s32)
private theorem row76 (k : Nat) (h : Island (288*k+76)) : Reach k := by
  apply Classical.byContradiction
  intro no
  let x := 288*k+76
  obtain ⟨l,r,m⟩ := seed k 76 h
  have s1 : ink x k 864 230=1 := (odd x k 288 76).symm.trans m
  have s2 : ink x k 432 115=1 := (even x k 432 115).symm.trans s1
  have s3 : ink x k 648 173=1 := (odd x k 216 57).symm.trans s2
  have s4 : ink x k 972 260=1 := (odd x k 324 86).symm.trans s3
  have s5 : ink x k 1944 520=1 := (even x k 972 260).trans s4
  have s6 : ink x k 3888 1040=1 := (even x k 1944 520).trans s5
  have s7 : ink x k 7776 2080=1 := (even x k 3888 1040).trans s6
  have s8 : ink x k 15552 4160=1 := (even x k 7776 2080).trans s7
  have s9 : ink x k 10368 2773=1 := (odd x k 5184 1386).trans s8
  have s10 : ink x k 20736 5546=1 := (even x k 10368 2773).trans s9
  have s11 : ink x k 13824 3697=1 := (odd x k 6912 1848).trans s10
  have s12 : ink x k 27648 7394=1 := (even x k 13824 3697).trans s11
  have s13 : ink x k 18432 4929=1 := (odd x k 9216 2464).trans s12
  have s15 : ink x k 576 154=0 := (even x k 288 77).trans r
  have s16 : ink x k 1152 308=0 := (even x k 576 154).trans s15
  have s17 : ink x k 2304 616=0 := (even x k 1152 308).trans s16
  have s18 : ink x k 4608 1232=0 := (even x k 2304 616).trans s17
  have s19 : ink x k 9216 2464=0 := (even x k 4608 1232).trans s18
  have s20 : ink x k 9216 2465=1 := IslandRules.right (law x k 9216 2464 no (by decide)) s13 s19 (by decide)
  have s21 : ink x k 6144 1643=1 := (odd x k 3072 821).trans s20
  have s22 : ink x k 3072 821=0 := (odd x k 1536 410).trans s18
  have s23 : ink x k 2048 547=0 := (odd x k 1024 273).trans s22
  have s24 : ink x k 768 205=0 := (odd x k 384 102).trans s16
  have s25 : ink x k 1536 410=0 := (even x k 768 205).trans s24
  have s26 : ink x k 1024 273=0 := (odd x k 512 136).trans s25
  have s27 : ink x k 1728 460=1 := (even x k 864 230).trans s1
  have s28 : ink x k 3456 920=1 := (even x k 1728 460).trans s27
  have s29 : ink x k 2304 613=1 := (odd x k 1152 306).trans s28
  have s30 : ink x k 4608 1226=1 := (even x k 2304 613).trans s29
  have s31 : ink x k 3072 817=1 := (odd x k 1536 408).trans s30
  have s32 : ink x k 192 51=0 := (odd x k 96 25).trans r
  have s33 : ink x k 384 102=0 := (even x k 192 51).trans s32
  have s34 : ink x k 768 204=0 := (even x k 384 102).trans s33
  have s35 : ink x k 1536 408=0 := (even x k 768 204).trans s34
  have s36 : ink x k 1536 409=1 := IslandRules.right (law x k 1536 408 no (by decide)) s31 s35 (by decide)
  have s37 : ink x k 3072 818=1 := (even x k 1536 409).trans s36
  have s38 : ink x k 2048 545=1 := (odd x k 1024 272).trans s37
  have s39 : ink x k 1024 272=1 := IslandRules.left (law x k 1024 272 no (by decide)) s38 s26 (by decide)
  have s40 : ink x k 512 136=1 := (even x k 512 136).symm.trans s39
  have s41 : ink x k 512 137=0 := IslandRules.right (law x k 512 136 no (by decide)) s26 s40 (by decide)
  have s42 : ink x k 1024 274=0 := (even x k 512 137).trans s41
  have s43 : ink x k 2048 548=0 := (even x k 1024 274).trans s42
  have s44 : ink x k 4096 1095=0 := IslandRules.mid (law x k 2048 547 no (by decide)) s23 s43
  have s45 : ink x k 6144 1643=0 := (odd x k 2048 547).symm.trans s44
  exact (by decide : 1≠0) (s21.symm.trans s45)
private theorem row84 (k : Nat) (h : Island (288*k+84)) : Reach k := by
  apply Classical.byContradiction
  intro no
  let x := 288*k+84
  obtain ⟨l,r,m⟩ := seed k 84 h
  have s1 : ink x k 864 254=1 := (odd x k 288 84).symm.trans m
  have s2 : ink x k 432 127=1 := (even x k 432 127).symm.trans s1
  have s3 : ink x k 648 191=1 := (odd x k 216 63).symm.trans s2
  have s4 : ink x k 1296 382=1 := (even x k 648 191).trans s3
  have s5 : ink x k 2592 764=1 := (even x k 1296 382).trans s4
  have s6 : ink x k 1728 509=1 := (odd x k 864 254).trans s5
  have s7 : ink x k 3456 1018=1 := (even x k 1728 509).trans s6
  have s8 : ink x k 6912 2036=1 := (even x k 3456 1018).trans s7
  have s9 : ink x k 4608 1357=1 := (odd x k 2304 678).trans s8
  have s10 : ink x k 9216 2714=1 := (even x k 4608 1357).trans s9
  have s12 : ink x k 576 170=0 := (even x k 288 85).trans r
  have s13 : ink x k 384 113=0 := (odd x k 192 56).trans s12
  have s14 : ink x k 768 226=0 := (even x k 384 113).trans s13
  have s15 : ink x k 1536 452=0 := (even x k 768 226).trans s14
  have s16 : ink x k 3072 904=0 := (even x k 1536 452).trans s15
  have s17 : ink x k 1024 301=0 := (odd x k 512 150).trans s15
  have s18 : ink x k 432 128=0 := (odd x k 144 42).symm.trans r
  have s19 : ink x k 864 256=0 := (even x k 432 128).trans s18
  have s20 : ink x k 1728 512=0 := (even x k 864 256).trans s19
  have s21 : ink x k 1152 341=0 := (odd x k 576 170).trans s20
  have s22 : ink x k 768 227=0 := (odd x k 384 113).trans s21
  have s23 : ink x k 512 151=0 := (odd x k 256 75).trans s22
  have s24 : ink x k 1024 302=0 := (even x k 512 151).trans s23
  have s25 : ink x k 2048 603=0 := IslandRules.mid (law x k 1024 301 no (by decide)) s17 s24
  have s26 : ink x k 3072 905=0 := (odd x k 1024 301).symm.trans s25
  have s27 : ink x k 6144 1809=0 := IslandRules.mid (law x k 3072 904 no (by decide)) s16 s26
  have s28 : ink x k 9216 2714=0 := (odd x k 3072 904).symm.trans s27
  exact (by decide : 1≠0) (s10.symm.trans s28)
private theorem row92 (k : Nat) (h : Island (288*k+92)) : Reach k := by
  apply Classical.byContradiction
  intro no
  let x := 288*k+92
  obtain ⟨l,r,m⟩ := seed k 92 h
  have s1 : ink x k 384 123=1 := (odd x k 192 61).trans m
  have s3 : ink x k 192 61=0 := (odd x k 96 30).trans l
  have s4 : ink x k 192 62=1 := IslandRules.right (law x k 192 61 no (by decide)) s1 s3 (by decide)
  have s5 : ink x k 96 31=1 := (even x k 96 31).symm.trans s4
  have s6 : ink x k 144 47=1 := (odd x k 48 15).symm.trans s5
  have s7 : ink x k 216 71=1 := (odd x k 72 23).symm.trans s6
  have s8 : ink x k 432 142=1 := (even x k 216 71).trans s7
  have s9 : ink x k 864 284=1 := (even x k 432 142).trans s8
  have s10 : ink x k 1728 568=1 := (even x k 864 284).trans s9
  have s11 : ink x k 3456 1136=1 := (even x k 1728 568).trans s10
  have s12 : ink x k 2304 757=1 := (odd x k 1152 378).trans s11
  have s13 : ink x k 4608 1514=1 := (even x k 2304 757).trans s12
  have s14 : ink x k 3072 1009=1 := (odd x k 1536 504).trans s13
  have s15 : ink x k 144 46=0 := (even x k 144 46).symm.trans l
  have s16 : ink x k 72 23=0 := (even x k 72 23).symm.trans s15
  have s17 : ink x k 108 35=0 := (odd x k 36 11).symm.trans s16
  have s18 : ink x k 162 53=0 := (odd x k 54 17).symm.trans s17
  have s19 : ink x k 324 106=0 := (even x k 162 53).trans s18
  have s20 : ink x k 648 212=0 := (even x k 324 106).trans s19
  have s21 : ink x k 1296 424=0 := (even x k 648 212).trans s20
  have s22 : ink x k 2592 848=0 := (even x k 1296 424).trans s21
  have s23 : ink x k 1728 565=0 := (odd x k 864 282).trans s22
  have s24 : ink x k 3456 1130=0 := (even x k 1728 565).trans s23
  have s25 : ink x k 2304 753=0 := (odd x k 1152 376).trans s24
  have s26 : ink x k 288 94=1 := (even x k 144 47).trans s6
  have s27 : ink x k 576 188=1 := (even x k 288 94).trans s26
  have s28 : ink x k 1152 376=1 := (even x k 576 188).trans s27
  have s29 : ink x k 1152 377=0 := IslandRules.right (law x k 1152 376 no (by decide)) s25 s28 (by decide)
  have s30 : ink x k 768 251=0 := (odd x k 384 125).trans s29
  have s31 : ink x k 384 125=1 := (odd x k 192 62).trans s27
  have s32 : ink x k 384 126=0 := IslandRules.right (law x k 384 125 no (by decide)) s30 s31 (by decide)
  have s33 : ink x k 768 252=0 := (even x k 384 126).trans s32
  have s34 : ink x k 1536 504=0 := (even x k 768 252).trans s33
  have s35 : ink x k 243 80=0 := (odd x k 81 26).symm.trans s18
  have s36 : ink x k 486 160=0 := (even x k 243 80).trans s35
  have s37 : ink x k 972 320=0 := (even x k 486 160).trans s36
  have s38 : ink x k 1944 640=0 := (even x k 972 320).trans s37
  have s39 : ink x k 3888 1280=0 := (even x k 1944 640).trans s38
  have s40 : ink x k 2592 853=0 := (odd x k 1296 426).trans s39
  have s41 : ink x k 5184 1706=0 := (even x k 2592 853).trans s40
  have s42 : ink x k 3456 1137=0 := (odd x k 1728 568).trans s41
  have s43 : ink x k 1728 569=0 := IslandRules.right (law x k 1728 568 no (by decide)) s42 s10 (by decide)
  have s44 : ink x k 1152 379=0 := (odd x k 576 189).trans s43
  have s45 : ink x k 2304 758=0 := (even x k 1152 379).trans s44
  have s46 : ink x k 1536 505=0 := (odd x k 768 252).trans s45
  have s47 : ink x k 3072 1009=0 := IslandRules.mid (law x k 1536 504 no (by decide)) s34 s46
  exact (by decide : 1≠0) (s14.symm.trans s47)
private theorem row100 (k : Nat) (h : Island (288*k+100)) : Reach k := by
  apply Classical.byContradiction
  intro no
  let x := 288*k+100
  obtain ⟨l,r,m⟩ := seed k 100 h
  have s1 : ink x k 576 202=0 := (even x k 288 101).trans r
  have s2 : ink x k 1152 404=0 := (even x k 576 202).trans s1
  have s3 : ink x k 2304 808=0 := (even x k 1152 404).trans s2
  have s4 : ink x k 4608 1616=0 := (even x k 2304 808).trans s3
  have s5 : ink x k 9216 3232=0 := (even x k 4608 1616).trans s4
  have s6 : ink x k 18432 6464=0 := (even x k 9216 3232).trans s5
  have s7 : ink x k 12288 4309=0 := (odd x k 6144 2154).trans s6
  have s8 : ink x k 24576 8618=0 := (even x k 12288 4309).trans s7
  have s9 : ink x k 16384 5745=0 := (odd x k 8192 2872).trans s8
  have s11 : ink x k 864 302=1 := (odd x k 288 100).symm.trans m
  have s12 : ink x k 432 151=1 := (even x k 432 151).symm.trans s11
  have s13 : ink x k 648 227=1 := (odd x k 216 75).symm.trans s12
  have s14 : ink x k 972 341=1 := (odd x k 324 113).symm.trans s13
  have s15 : ink x k 1944 682=1 := (even x k 972 341).trans s14
  have s16 : ink x k 3888 1364=1 := (even x k 1944 682).trans s15
  have s17 : ink x k 7776 2728=1 := (even x k 3888 1364).trans s16
  have s18 : ink x k 15552 5456=1 := (even x k 7776 2728).trans s17
  have s19 : ink x k 10368 3637=1 := (odd x k 5184 1818).trans s18
  have s20 : ink x k 20736 7274=1 := (even x k 10368 3637).trans s19
  have s21 : ink x k 13824 4849=1 := (odd x k 6912 2424).trans s20
  have s22 : ink x k 27648 9698=1 := (even x k 13824 4849).trans s21
  have s23 : ink x k 18432 6465=1 := (odd x k 9216 3232).trans s22
  have s24 : ink x k 9216 3233=1 := IslandRules.right (law x k 9216 3232 no (by decide)) s23 s5 (by decide)
  have s25 : ink x k 6144 2155=1 := (odd x k 3072 1077).trans s24
  have s26 : ink x k 12288 4310=1 := (even x k 6144 2155).trans s25
  have s27 : ink x k 8192 2873=1 := (odd x k 4096 1436).trans s26
  have s28 : ink x k 8192 2872=0 := IslandRules.left (law x k 8192 2872 no (by decide)) s9 s27 (by decide)
  have s29 : ink x k 4096 1436=0 := (even x k 4096 1436).symm.trans s28
  have s30 : ink x k 1296 454=1 := (even x k 648 227).trans s13
  have s31 : ink x k 2592 908=1 := (even x k 1296 454).trans s30
  have s32 : ink x k 5184 1816=1 := (even x k 2592 908).trans s31
  have s33 : ink x k 10368 3632=1 := (even x k 5184 1816).trans s32
  have s34 : ink x k 20736 7264=1 := (even x k 10368 3632).trans s33
  have s35 : ink x k 41472 14528=1 := (even x k 20736 7264).trans s34
  have s36 : ink x k 27648 9685=1 := (odd x k 13824 4842).trans s35
  have s37 : ink x k 55296 19370=1 := (even x k 27648 9685).trans s36
  have s38 : ink x k 36864 12913=1 := (odd x k 18432 6456).trans s37
  have s39 : ink x k 73728 25826=1 := (even x k 36864 12913).trans s38
  have s40 : ink x k 49152 17217=1 := (odd x k 24576 8608).trans s39
  have s41 : ink x k 768 269=0 := (odd x k 384 134).trans s2
  have s42 : ink x k 1536 538=0 := (even x k 768 269).trans s41
  have s43 : ink x k 3072 1076=0 := (even x k 1536 538).trans s42
  have s44 : ink x k 6144 2152=0 := (even x k 3072 1076).trans s43
  have s45 : ink x k 12288 4304=0 := (even x k 6144 2152).trans s44
  have s46 : ink x k 24576 8608=0 := (even x k 12288 4304).trans s45
  have s47 : ink x k 24576 8609=1 := IslandRules.right (law x k 24576 8608 no (by decide)) s40 s46 (by decide)
  have s48 : ink x k 12288 4305=1 := IslandRules.right (law x k 12288 4304 no (by decide)) s47 s45 (by decide)
  have s49 : ink x k 6144 2153=1 := IslandRules.right (law x k 6144 2152 no (by decide)) s48 s44 (by decide)
  have s50 : ink x k 4096 1435=1 := (odd x k 2048 717).trans s49
  have s51 : ink x k 2048 717=0 := (odd x k 1024 358).trans s43
  have s52 : ink x k 2048 718=1 := IslandRules.right (law x k 2048 717 no (by decide)) s50 s51 (by decide)
  have s53 : ink x k 4096 1436=1 := (even x k 2048 718).trans s52
  exact (by decide : 0≠1) (s29.symm.trans s53)
private theorem row101 (k : Nat) (h : Island (288*k+101)) : Reach k := by
  apply Classical.byContradiction
  intro no
  let x := 288*k+101
  obtain ⟨l,r,m⟩ := seed k 101 h
  have s1 : ink x k 384 135=1 := (odd x k 192 67).trans m
  have s3 : ink x k 192 67=0 := (odd x k 96 33).trans l
  have s4 : ink x k 192 68=1 := IslandRules.right (law x k 192 67 no (by decide)) s1 s3 (by decide)
  have s5 : ink x k 128 45=1 := (odd x k 64 22).trans s4
  have s6 : ink x k 256 90=1 := (even x k 128 45).trans s5
  have s7 : ink x k 512 180=1 := (even x k 256 90).trans s6
  have s8 : ink x k 1024 360=1 := (even x k 512 180).trans s7
  have s9 : ink x k 2048 720=1 := (even x k 1024 360).trans s8
  have s10 : ink x k 4096 1440=1 := (even x k 2048 720).trans s9
  have s11 : ink x k 1152 406=1 := (even x k 576 203).trans m
  have s12 : ink x k 2304 812=1 := (even x k 1152 406).trans s11
  have s13 : ink x k 1536 541=1 := (odd x k 768 270).trans s12
  have s14 : ink x k 3072 1082=1 := (even x k 1536 541).trans s13
  have s15 : ink x k 2048 721=1 := (odd x k 1024 360).trans s14
  have s16 : ink x k 4096 1441=1 := IslandRules.mid (law x k 2048 720 no (by decide)) s9 s15
  have s17 : ink x k 8192 2881=1 := IslandRules.mid (law x k 4096 1440 no (by decide)) s10 s16
  have s18 : ink x k 432 152=0 := (odd x k 144 50).symm.trans l
  have s19 : ink x k 864 304=0 := (even x k 432 152).trans s18
  have s20 : ink x k 1728 608=0 := (even x k 864 304).trans s19
  have s21 : ink x k 3456 1216=0 := (even x k 1728 608).trans s20
  have s22 : ink x k 6912 2432=0 := (even x k 3456 1216).trans s21
  have s23 : ink x k 4608 1621=0 := (odd x k 2304 810).trans s22
  have s24 : ink x k 9216 3242=0 := (even x k 4608 1621).trans s23
  have s25 : ink x k 6144 2161=0 := (odd x k 3072 1080).trans s24
  have s26 : ink x k 12288 4322=0 := (even x k 6144 2161).trans s25
  have s27 : ink x k 8192 2881=0 := (odd x k 4096 1440).trans s26
  exact (by decide : 1≠0) (s17.symm.trans s27)
private theorem row108 (k : Nat) (h : Island (288*k+108)) : Reach k := by
  apply Classical.byContradiction
  intro no
  let x := 288*k+108
  obtain ⟨l,r,m⟩ := seed k 108 h
  have s1 : ink x k 1152 434=1 := (even x k 576 217).trans m
  have s2 : ink x k 768 289=1 := (odd x k 384 144).trans s1
  have s4 : ink x k 576 218=0 := (even x k 288 109).trans r
  have s5 : ink x k 384 145=0 := (odd x k 192 72).trans s4
  have s6 : ink x k 384 144=1 := IslandRules.left (law x k 384 144 no (by decide)) s2 s5 (by decide)
  have s7 : ink x k 192 72=1 := (even x k 192 72).symm.trans s6
  have s8 : ink x k 96 36=1 := (even x k 96 36).symm.trans s7
  have s9 : ink x k 48 18=1 := (even x k 48 18).symm.trans s8
  have s10 : ink x k 24 9=1 := (even x k 24 9).symm.trans s9
  have s11 : ink x k 36 14=1 := (odd x k 12 4).symm.trans s10
  have s12 : ink x k 72 28=1 := (even x k 36 14).trans s11
  have s13 : ink x k 144 56=1 := (even x k 72 28).trans s12
  have s14 : ink x k 768 290=0 := (even x k 384 145).trans s5
  have s15 : ink x k 512 193=0 := (odd x k 256 96).trans s14
  have s16 : ink x k 1536 578=1 := (even x k 768 289).trans s2
  have s17 : ink x k 1024 385=1 := (odd x k 512 192).trans s16
  have s18 : ink x k 512 192=1 := IslandRules.left (law x k 512 192 no (by decide)) s17 s15 (by decide)
  have s19 : ink x k 256 96=1 := (even x k 256 96).symm.trans s18
  have s20 : ink x k 256 97=0 := IslandRules.right (law x k 256 96 no (by decide)) s15 s19 (by decide)
  have s21 : ink x k 128 48=1 := (even x k 128 48).symm.trans s19
  have s22 : ink x k 128 49=0 := IslandRules.right (law x k 128 48 no (by decide)) s20 s21 (by decide)
  have s23 : ink x k 192 74=0 := (odd x k 64 24).symm.trans s22
  have s24 : ink x k 96 37=0 := (even x k 96 37).symm.trans s23
  have s25 : ink x k 144 56=0 := (odd x k 48 18).symm.trans s24
  exact (by decide : 1≠0) (s13.symm.trans s25)
private theorem row116 (k : Nat) (h : Island (288*k+116)) : Reach k := by
  apply Classical.byContradiction
  intro no
  let x := 288*k+116
  obtain ⟨l,r,m⟩ := seed k 116 h
  have s1 : ink x k 432 176=0 := (odd x k 144 58).symm.trans r
  have s2 : ink x k 864 352=0 := (even x k 432 176).trans s1
  have s3 : ink x k 1728 704=0 := (even x k 864 352).trans s2
  have s4 : ink x k 1152 469=0 := (odd x k 576 234).trans s3
  have s5 : ink x k 2304 938=0 := (even x k 1152 469).trans s4
  have s6 : ink x k 1536 625=0 := (odd x k 768 312).trans s5
  have s7 : ink x k 3072 1250=0 := (even x k 1536 625).trans s6
  have s8 : ink x k 2048 833=0 := (odd x k 1024 416).trans s7
  have s10 : ink x k 384 155=1 := (odd x k 192 77).trans m
  have s11 : ink x k 256 103=1 := (odd x k 128 51).trans s10
  have s13 : ink x k 192 77=0 := (odd x k 96 38).trans l
  have s14 : ink x k 128 51=0 := (odd x k 64 25).trans s13
  have s15 : ink x k 128 52=1 := IslandRules.right (law x k 128 51 no (by decide)) s11 s14 (by decide)
  have s16 : ink x k 256 104=1 := (even x k 128 52).trans s15
  have s17 : ink x k 512 208=1 := (even x k 256 104).trans s16
  have s18 : ink x k 1024 416=1 := (even x k 512 208).trans s17
  have s19 : ink x k 1024 417=0 := IslandRules.right (law x k 1024 416 no (by decide)) s8 s18 (by decide)
  have s20 : ink x k 192 78=1 := IslandRules.right (law x k 192 77 no (by decide)) s10 s13 (by decide)
  have s21 : ink x k 96 39=1 := (even x k 96 39).symm.trans s20
  have s22 : ink x k 144 59=1 := (odd x k 48 19).symm.trans s21
  have s23 : ink x k 288 118=1 := (even x k 144 59).trans s22
  have s24 : ink x k 576 236=1 := (even x k 288 118).trans s23
  have s25 : ink x k 384 157=1 := (odd x k 192 78).trans s24
  have s26 : ink x k 768 314=1 := (even x k 384 157).trans s25
  have s27 : ink x k 512 209=1 := (odd x k 256 104).trans s26
  have s28 : ink x k 1024 417=1 := IslandRules.mid (law x k 512 208 no (by decide)) s17 s27
  exact (by decide : 0≠1) (s19.symm.trans s28)
private theorem row124 (k : Nat) (h : Island (288*k+124)) : Reach k := by
  apply Classical.byContradiction
  intro no
  let x := 288*k+124
  obtain ⟨l,r,m⟩ := seed k 124 h
  have s1 : ink x k 864 374=1 := (odd x k 288 124).symm.trans m
  have s2 : ink x k 432 187=1 := (even x k 432 187).symm.trans s1
  have s3 : ink x k 648 281=1 := (odd x k 216 93).symm.trans s2
  have s4 : ink x k 972 422=1 := (odd x k 324 140).symm.trans s3
  have s5 : ink x k 1944 844=1 := (even x k 972 422).trans s4
  have s6 : ink x k 3888 1688=1 := (even x k 1944 844).trans s5
  have s7 : ink x k 7776 3376=1 := (even x k 3888 1688).trans s6
  have s8 : ink x k 15552 6752=1 := (even x k 7776 3376).trans s7
  have s9 : ink x k 10368 4501=1 := (odd x k 5184 2250).trans s8
  have s10 : ink x k 20736 9002=1 := (even x k 10368 4501).trans s9
  have s11 : ink x k 13824 6001=1 := (odd x k 6912 3000).trans s10
  have s12 : ink x k 27648 12002=1 := (even x k 13824 6001).trans s11
  have s13 : ink x k 18432 8001=1 := (odd x k 9216 4000).trans s12
  have s15 : ink x k 576 250=0 := (even x k 288 125).trans r
  have s16 : ink x k 1152 500=0 := (even x k 576 250).trans s15
  have s17 : ink x k 2304 1000=0 := (even x k 1152 500).trans s16
  have s18 : ink x k 4608 2000=0 := (even x k 2304 1000).trans s17
  have s19 : ink x k 9216 4000=0 := (even x k 4608 2000).trans s18
  have s20 : ink x k 9216 4001=1 := IslandRules.right (law x k 9216 4000 no (by decide)) s13 s19 (by decide)
  have s21 : ink x k 3072 1333=0 := (odd x k 1536 666).trans s18
  have s22 : ink x k 6144 2666=0 := (even x k 3072 1333).trans s21
  have s23 : ink x k 4096 1777=0 := (odd x k 2048 888).trans s22
  have s24 : ink x k 1728 748=1 := (even x k 864 374).trans s1
  have s25 : ink x k 3456 1496=1 := (even x k 1728 748).trans s24
  have s26 : ink x k 2304 997=1 := (odd x k 1152 498).trans s25
  have s27 : ink x k 4608 1994=1 := (even x k 2304 997).trans s26
  have s28 : ink x k 3072 1329=1 := (odd x k 1536 664).trans s27
  have s29 : ink x k 192 83=0 := (odd x k 96 41).trans r
  have s30 : ink x k 384 166=0 := (even x k 192 83).trans s29
  have s31 : ink x k 768 332=0 := (even x k 384 166).trans s30
  have s32 : ink x k 1536 664=0 := (even x k 768 332).trans s31
  have s33 : ink x k 1536 665=1 := IslandRules.right (law x k 1536 664 no (by decide)) s28 s32 (by decide)
  have s34 : ink x k 1024 443=1 := (odd x k 512 221).trans s33
  have s35 : ink x k 512 221=0 := (odd x k 256 110).trans s31
  have s36 : ink x k 512 222=1 := IslandRules.right (law x k 512 221 no (by decide)) s34 s35 (by decide)
  have s37 : ink x k 1024 444=1 := (even x k 512 222).trans s36
  have s38 : ink x k 2048 888=1 := (even x k 1024 444).trans s37
  have s39 : ink x k 2048 889=0 := IslandRules.right (law x k 2048 888 no (by decide)) s23 s38 (by decide)
  have s40 : ink x k 3072 1334=0 := (odd x k 1024 444).symm.trans s39
  have s41 : ink x k 6144 2667=0 := IslandRules.mid (law x k 3072 1333 no (by decide)) s21 s40
  have s42 : ink x k 9216 4001=0 := (odd x k 3072 1333).symm.trans s41
  exact (by decide : 1≠0) (s20.symm.trans s42)
private theorem row132 (k : Nat) (h : Island (288*k+132)) : Reach k := by
  apply Classical.byContradiction
  intro no
  let x := 288*k+132
  obtain ⟨l,r,m⟩ := seed k 132 h
  have s1 : ink x k 864 398=1 := (odd x k 288 132).symm.trans m
  have s2 : ink x k 432 199=1 := (even x k 432 199).symm.trans s1
  have s3 : ink x k 648 299=1 := (odd x k 216 99).symm.trans s2
  have s4 : ink x k 1296 598=1 := (even x k 648 299).trans s3
  have s5 : ink x k 2592 1196=1 := (even x k 1296 598).trans s4
  have s6 : ink x k 1728 797=1 := (odd x k 864 398).trans s5
  have s7 : ink x k 3456 1594=1 := (even x k 1728 797).trans s6
  have s8 : ink x k 6912 3188=1 := (even x k 3456 1594).trans s7
  have s9 : ink x k 4608 2125=1 := (odd x k 2304 1062).trans s8
  have s10 : ink x k 9216 4250=1 := (even x k 4608 2125).trans s9
  have s11 : ink x k 6144 2833=1 := (odd x k 3072 1416).trans s10
  have s12 : ink x k 12288 5666=1 := (even x k 6144 2833).trans s11
  have s14 : ink x k 576 266=0 := (even x k 288 133).trans r
  have s15 : ink x k 384 177=0 := (odd x k 192 88).trans s14
  have s16 : ink x k 1152 530=1 := (even x k 576 265).trans m
  have s17 : ink x k 768 353=1 := (odd x k 384 176).trans s16
  have s18 : ink x k 384 176=1 := IslandRules.left (law x k 384 176 no (by decide)) s17 s15 (by decide)
  have s19 : ink x k 192 88=1 := (even x k 192 88).symm.trans s18
  have s20 : ink x k 192 89=0 := IslandRules.right (law x k 192 88 no (by decide)) s15 s19 (by decide)
  have s21 : ink x k 128 59=0 := (odd x k 64 29).trans s20
  have s22 : ink x k 256 118=0 := (even x k 128 59).trans s21
  have s23 : ink x k 512 236=0 := (even x k 256 118).trans s22
  have s24 : ink x k 1024 472=0 := (even x k 512 236).trans s23
  have s25 : ink x k 2048 944=0 := (even x k 1024 472).trans s24
  have s26 : ink x k 4096 1888=0 := (even x k 2048 944).trans s25
  have s27 : ink x k 1152 532=0 := (even x k 576 266).trans s14
  have s28 : ink x k 2304 1064=0 := (even x k 1152 532).trans s27
  have s29 : ink x k 1536 709=0 := (odd x k 768 354).trans s28
  have s30 : ink x k 3072 1418=0 := (even x k 1536 709).trans s29
  have s31 : ink x k 2048 945=0 := (odd x k 1024 472).trans s30
  have s32 : ink x k 4096 1889=0 := IslandRules.mid (law x k 2048 944 no (by decide)) s25 s31
  have s33 : ink x k 8192 3777=0 := IslandRules.mid (law x k 4096 1888 no (by decide)) s26 s32
  have s34 : ink x k 12288 5666=0 := (odd x k 4096 1888).symm.trans s33
  exact (by decide : 1≠0) (s12.symm.trans s34)
private theorem row133 (k : Nat) (h : Island (288*k+133)) : Reach k := by
  apply Classical.byContradiction
  intro no
  let x := 288*k+133
  obtain ⟨l,r,m⟩ := seed k 133 h
  have s1 : ink x k 864 401=1 := (odd x k 288 133).symm.trans m
  have s2 : ink x k 1728 802=1 := (even x k 864 401).trans s1
  have s3 : ink x k 3456 1604=1 := (even x k 1728 802).trans s2
  have s4 : ink x k 2304 1069=1 := (odd x k 1152 534).trans s3
  have s5 : ink x k 4608 2138=1 := (even x k 2304 1069).trans s4
  have s6 : ink x k 3072 1425=1 := (odd x k 1536 712).trans s5
  have s8 : ink x k 192 89=0 := (odd x k 96 44).trans r
  have s9 : ink x k 384 178=0 := (even x k 192 89).trans s8
  have s10 : ink x k 768 356=0 := (even x k 384 178).trans s9
  have s11 : ink x k 1536 712=0 := (even x k 768 356).trans s10
  have s12 : ink x k 1536 713=1 := IslandRules.right (law x k 1536 712 no (by decide)) s6 s11 (by decide)
  have s13 : ink x k 1024 475=1 := (odd x k 512 237).trans s12
  have s14 : ink x k 512 237=0 := (odd x k 256 118).trans s10
  have s15 : ink x k 144 67=0 := (even x k 144 67).symm.trans r
  have s16 : ink x k 216 101=0 := (odd x k 72 33).symm.trans s15
  have s17 : ink x k 432 202=0 := (even x k 216 101).trans s16
  have s18 : ink x k 864 404=0 := (even x k 432 202).trans s17
  have s19 : ink x k 576 269=0 := (odd x k 288 134).trans s18
  have s20 : ink x k 384 179=0 := (odd x k 192 89).trans s19
  have s21 : ink x k 256 119=0 := (odd x k 128 59).trans s20
  have s22 : ink x k 512 238=0 := (even x k 256 119).trans s21
  have s23 : ink x k 1024 475=0 := IslandRules.mid (law x k 512 237 no (by decide)) s14 s22
  exact (by decide : 1≠0) (s13.symm.trans s23)
private theorem row140 (k : Nat) (h : Island (288*k+140)) : Reach k := by
  apply Classical.byContradiction
  intro no
  let x := 288*k+140
  obtain ⟨l,r,m⟩ := seed k 140 h
  have s1 : ink x k 384 187=1 := (odd x k 192 93).trans m
  have s3 : ink x k 192 93=0 := (odd x k 96 46).trans l
  have s4 : ink x k 192 94=1 := IslandRules.right (law x k 192 93 no (by decide)) s1 s3 (by decide)
  have s5 : ink x k 96 47=1 := (even x k 96 47).symm.trans s4
  have s6 : ink x k 64 31=1 := (odd x k 32 15).trans s5
  have s7 : ink x k 128 62=1 := (even x k 64 31).trans s6
  have s8 : ink x k 256 124=1 := (even x k 128 62).trans s7
  have s9 : ink x k 576 280=0 := (even x k 288 140).trans l
  have s10 : ink x k 1152 560=0 := (even x k 576 280).trans s9
  have s11 : ink x k 768 373=0 := (odd x k 384 186).trans s10
  have s12 : ink x k 1536 746=0 := (even x k 768 373).trans s11
  have s13 : ink x k 1024 497=0 := (odd x k 512 248).trans s12
  have s14 : ink x k 768 374=1 := (even x k 384 187).trans s1
  have s15 : ink x k 512 249=1 := (odd x k 256 124).trans s14
  have s16 : ink x k 512 248=0 := IslandRules.left (law x k 512 248 no (by decide)) s13 s15 (by decide)
  have s17 : ink x k 256 124=0 := (even x k 256 124).symm.trans s16
  exact (by decide : 1≠0) (s8.symm.trans s17)
private theorem row148 (k : Nat) (h : Island (288*k+148)) : Reach k := by
  apply Classical.byContradiction
  intro no
  let x := 288*k+148
  obtain ⟨l,r,m⟩ := seed k 148 h
  have s1 : ink x k 864 446=1 := (odd x k 288 148).symm.trans m
  have s2 : ink x k 432 223=1 := (even x k 432 223).symm.trans s1
  have s3 : ink x k 648 335=1 := (odd x k 216 111).symm.trans s2
  have s4 : ink x k 972 503=1 := (odd x k 324 167).symm.trans s3
  have s5 : ink x k 1944 1006=1 := (even x k 972 503).trans s4
  have s6 : ink x k 3888 2012=1 := (even x k 1944 1006).trans s5
  have s7 : ink x k 7776 4024=1 := (even x k 3888 2012).trans s6
  have s8 : ink x k 15552 8048=1 := (even x k 7776 4024).trans s7
  have s9 : ink x k 10368 5365=1 := (odd x k 5184 2682).trans s8
  have s10 : ink x k 20736 10730=1 := (even x k 10368 5365).trans s9
  have s11 : ink x k 13824 7153=1 := (odd x k 6912 3576).trans s10
  have s12 : ink x k 27648 14306=1 := (even x k 13824 7153).trans s11
  have s13 : ink x k 18432 9537=1 := (odd x k 9216 4768).trans s12
  have s15 : ink x k 576 298=0 := (even x k 288 149).trans r
  have s16 : ink x k 1152 596=0 := (even x k 576 298).trans s15
  have s17 : ink x k 2304 1192=0 := (even x k 1152 596).trans s16
  have s18 : ink x k 4608 2384=0 := (even x k 2304 1192).trans s17
  have s19 : ink x k 9216 4768=0 := (even x k 4608 2384).trans s18
  have s20 : ink x k 9216 4769=1 := IslandRules.right (law x k 9216 4768 no (by decide)) s13 s19 (by decide)
  have s21 : ink x k 6144 3179=1 := (odd x k 3072 1589).trans s20
  have s22 : ink x k 3072 1589=0 := (odd x k 1536 794).trans s18
  have s23 : ink x k 2048 1059=0 := (odd x k 1024 529).trans s22
  have s24 : ink x k 768 397=0 := (odd x k 384 198).trans s16
  have s25 : ink x k 1536 794=0 := (even x k 768 397).trans s24
  have s26 : ink x k 1024 529=0 := (odd x k 512 264).trans s25
  have s27 : ink x k 1728 892=1 := (even x k 864 446).trans s1
  have s28 : ink x k 3456 1784=1 := (even x k 1728 892).trans s27
  have s29 : ink x k 2304 1189=1 := (odd x k 1152 594).trans s28
  have s30 : ink x k 4608 2378=1 := (even x k 2304 1189).trans s29
  have s31 : ink x k 3072 1585=1 := (odd x k 1536 792).trans s30
  have s32 : ink x k 192 99=0 := (odd x k 96 49).trans r
  have s33 : ink x k 384 198=0 := (even x k 192 99).trans s32
  have s34 : ink x k 768 396=0 := (even x k 384 198).trans s33
  have s35 : ink x k 1536 792=0 := (even x k 768 396).trans s34
  have s36 : ink x k 1536 793=1 := IslandRules.right (law x k 1536 792 no (by decide)) s31 s35 (by decide)
  have s37 : ink x k 3072 1586=1 := (even x k 1536 793).trans s36
  have s38 : ink x k 2048 1057=1 := (odd x k 1024 528).trans s37
  have s39 : ink x k 1024 528=1 := IslandRules.left (law x k 1024 528 no (by decide)) s38 s26 (by decide)
  have s40 : ink x k 512 264=1 := (even x k 512 264).symm.trans s39
  have s41 : ink x k 512 265=0 := IslandRules.right (law x k 512 264 no (by decide)) s26 s40 (by decide)
  have s42 : ink x k 1024 530=0 := (even x k 512 265).trans s41
  have s43 : ink x k 2048 1060=0 := (even x k 1024 530).trans s42
  have s44 : ink x k 4096 2119=0 := IslandRules.mid (law x k 2048 1059 no (by decide)) s23 s43
  have s45 : ink x k 6144 3179=0 := (odd x k 2048 1059).symm.trans s44
  exact (by decide : 1≠0) (s21.symm.trans s45)
private theorem row156 (k : Nat) (h : Island (288*k+156)) : Reach k := by
  apply Classical.byContradiction
  intro no
  let x := 288*k+156
  obtain ⟨l,r,m⟩ := seed k 156 h
  have s1 : ink x k 864 470=1 := (odd x k 288 156).symm.trans m
  have s2 : ink x k 432 235=1 := (even x k 432 235).symm.trans s1
  have s3 : ink x k 648 353=1 := (odd x k 216 117).symm.trans s2
  have s4 : ink x k 1296 706=1 := (even x k 648 353).trans s3
  have s5 : ink x k 2592 1412=1 := (even x k 1296 706).trans s4
  have s6 : ink x k 1728 941=1 := (odd x k 864 470).trans s5
  have s7 : ink x k 3456 1882=1 := (even x k 1728 941).trans s6
  have s8 : ink x k 6912 3764=1 := (even x k 3456 1882).trans s7
  have s9 : ink x k 4608 2509=1 := (odd x k 2304 1254).trans s8
  have s10 : ink x k 9216 5018=1 := (even x k 4608 2509).trans s9
  have s12 : ink x k 576 314=0 := (even x k 288 157).trans r
  have s13 : ink x k 384 209=0 := (odd x k 192 104).trans s12
  have s14 : ink x k 768 418=0 := (even x k 384 209).trans s13
  have s15 : ink x k 1536 836=0 := (even x k 768 418).trans s14
  have s16 : ink x k 3072 1672=0 := (even x k 1536 836).trans s15
  have s17 : ink x k 1024 557=0 := (odd x k 512 278).trans s15
  have s18 : ink x k 432 236=0 := (odd x k 144 78).symm.trans r
  have s19 : ink x k 864 472=0 := (even x k 432 236).trans s18
  have s20 : ink x k 1728 944=0 := (even x k 864 472).trans s19
  have s21 : ink x k 1152 629=0 := (odd x k 576 314).trans s20
  have s22 : ink x k 768 419=0 := (odd x k 384 209).trans s21
  have s23 : ink x k 512 279=0 := (odd x k 256 139).trans s22
  have s24 : ink x k 1024 558=0 := (even x k 512 279).trans s23
  have s25 : ink x k 2048 1115=0 := IslandRules.mid (law x k 1024 557 no (by decide)) s17 s24
  have s26 : ink x k 3072 1673=0 := (odd x k 1024 557).symm.trans s25
  have s27 : ink x k 6144 3345=0 := IslandRules.mid (law x k 3072 1672 no (by decide)) s16 s26
  have s28 : ink x k 9216 5018=0 := (odd x k 3072 1672).symm.trans s27
  exact (by decide : 1≠0) (s10.symm.trans s28)
private theorem row164 (k : Nat) (h : Island (288*k+164)) : Reach k := by
  apply Classical.byContradiction
  intro no
  let x := 288*k+164
  obtain ⟨l,r,m⟩ := seed k 164 h
  have s1 : ink x k 384 219=1 := (odd x k 192 109).trans m
  have s3 : ink x k 192 109=0 := (odd x k 96 54).trans l
  have s4 : ink x k 192 110=1 := IslandRules.right (law x k 192 109 no (by decide)) s1 s3 (by decide)
  have s5 : ink x k 96 55=1 := (even x k 96 55).symm.trans s4
  have s6 : ink x k 144 83=1 := (odd x k 48 27).symm.trans s5
  have s7 : ink x k 216 125=1 := (odd x k 72 41).symm.trans s6
  have s8 : ink x k 324 188=1 := (odd x k 108 62).symm.trans s7
  have s9 : ink x k 144 82=0 := (even x k 144 82).symm.trans l
  have s10 : ink x k 72 41=0 := (even x k 72 41).symm.trans s9
  have s11 : ink x k 108 62=0 := (odd x k 36 20).symm.trans s10
  have s12 : ink x k 54 31=0 := (even x k 54 31).symm.trans s11
  have s13 : ink x k 81 47=0 := (odd x k 27 15).symm.trans s12
  have s14 : ink x k 162 94=0 := (even x k 81 47).trans s13
  have s15 : ink x k 324 188=0 := (even x k 162 94).trans s14
  exact (by decide : 1≠0) (s8.symm.trans s15)
private theorem row165 (k : Nat) (h : Island (288*k+165)) : Reach k := by
  apply Classical.byContradiction
  intro no
  let x := 288*k+165
  obtain ⟨l,r,m⟩ := seed k 165 h
  have s1 : ink x k 1152 662=1 := (even x k 576 331).trans m
  have s2 : ink x k 2304 1324=1 := (even x k 1152 662).trans s1
  have s3 : ink x k 4608 2648=1 := (even x k 2304 1324).trans s2
  have s4 : ink x k 9216 5296=1 := (even x k 4608 2648).trans s3
  have s5 : ink x k 18432 10592=1 := (even x k 9216 5296).trans s4
  have s6 : ink x k 12288 7061=1 := (odd x k 6144 3530).trans s5
  have s7 : ink x k 8192 4707=1 := (odd x k 4096 2353).trans s6
  have s8 : ink x k 3072 1765=1 := (odd x k 1536 882).trans s3
  have s9 : ink x k 6144 3530=1 := (even x k 3072 1765).trans s8
  have s10 : ink x k 4096 2353=1 := (odd x k 2048 1176).trans s9
  have s12 : ink x k 576 332=0 := (even x k 288 166).trans r
  have s13 : ink x k 384 221=0 := (odd x k 192 110).trans s12
  have s14 : ink x k 256 147=0 := (odd x k 128 73).trans s13
  have s15 : ink x k 512 294=0 := (even x k 256 147).trans s14
  have s16 : ink x k 1024 588=0 := (even x k 512 294).trans s15
  have s17 : ink x k 2048 1176=0 := (even x k 1024 588).trans s16
  have s18 : ink x k 2048 1177=1 := IslandRules.right (law x k 2048 1176 no (by decide)) s10 s17 (by decide)
  have s19 : ink x k 4096 2354=1 := (even x k 2048 1177).trans s18
  have s20 : ink x k 8192 4708=1 := (even x k 4096 2354).trans s19
  have s21 : ink x k 16384 9415=1 := IslandRules.mid (law x k 8192 4707 no (by decide)) s7 s20
  have s22 : ink x k 24576 14123=1 := (odd x k 8192 4707).symm.trans s21
  have s23 : ink x k 36864 21185=1 := (odd x k 12288 7061).symm.trans s22
  have s24 : ink x k 55296 31778=1 := (odd x k 18432 10592).symm.trans s23
  have s25 : ink x k 27648 15889=1 := (even x k 27648 15889).symm.trans s24
  have s26 : ink x k 41472 23834=1 := (odd x k 13824 7944).symm.trans s25
  have s27 : ink x k 20736 11917=1 := (even x k 20736 11917).symm.trans s26
  have s28 : ink x k 31104 17876=1 := (odd x k 10368 5958).symm.trans s27
  have s29 : ink x k 15552 8938=1 := (even x k 15552 8938).symm.trans s28
  have s30 : ink x k 7776 4469=1 := (even x k 7776 4469).symm.trans s29
  have s31 : ink x k 11664 6704=1 := (odd x k 3888 2234).symm.trans s30
  have s33 : ink x k 432 248=0 := (odd x k 144 82).symm.trans l
  have s34 : ink x k 864 496=0 := (even x k 432 248).trans s33
  have s35 : ink x k 1728 992=0 := (even x k 864 496).trans s34
  have s36 : ink x k 3456 1984=0 := (even x k 1728 992).trans s35
  have s37 : ink x k 6912 3968=0 := (even x k 3456 1984).trans s36
  have s38 : ink x k 4608 2645=0 := (odd x k 2304 1322).trans s37
  have s39 : ink x k 3072 1763=0 := (odd x k 1536 881).trans s38
  have s40 : ink x k 2048 1175=0 := (odd x k 1024 587).trans s39
  have s41 : ink x k 4096 2351=0 := IslandRules.mid (law x k 2048 1175 no (by decide)) s40 s17
  have s42 : ink x k 6144 3527=0 := (odd x k 2048 1175).symm.trans s41
  have s43 : ink x k 9216 5291=0 := (odd x k 3072 1763).symm.trans s42
  have s44 : ink x k 13824 7937=0 := (odd x k 4608 2645).symm.trans s43
  have s45 : ink x k 20736 11906=0 := (odd x k 6912 3968).symm.trans s44
  have s46 : ink x k 10368 5953=0 := (even x k 10368 5953).symm.trans s45
  have s47 : ink x k 864 497=1 := (odd x k 288 165).symm.trans m
  have s48 : ink x k 1296 746=1 := (odd x k 432 248).symm.trans s47
  have s49 : ink x k 648 373=1 := (even x k 648 373).symm.trans s48
  have s50 : ink x k 972 560=1 := (odd x k 324 186).symm.trans s49
  have s51 : ink x k 486 280=1 := (even x k 486 280).symm.trans s50
  have s52 : ink x k 243 140=1 := (even x k 243 140).symm.trans s51
  have s53 : ink x k 162 93=1 := (odd x k 81 46).trans s52
  have s54 : ink x k 324 186=1 := (even x k 162 93).trans s53
  have s55 : ink x k 648 372=1 := (even x k 324 186).trans s54
  have s56 : ink x k 1296 744=1 := (even x k 648 372).trans s55
  have s57 : ink x k 2592 1488=1 := (even x k 1296 744).trans s56
  have s58 : ink x k 5184 2976=1 := (even x k 2592 1488).trans s57
  have s59 : ink x k 5184 2977=0 := IslandRules.right (law x k 5184 2976 no (by decide)) s46 s58 (by decide)
  have s60 : ink x k 2592 1489=0 := IslandRules.right (law x k 2592 1488 no (by decide)) s59 s57 (by decide)
  have s61 : ink x k 3888 2234=0 := (odd x k 1296 744).symm.trans s60
  have s62 : ink x k 1944 1117=0 := (even x k 1944 1117).symm.trans s61
  have s63 : ink x k 2916 1676=0 := (odd x k 972 558).symm.trans s62
  have s64 : ink x k 5832 3352=0 := (even x k 2916 1676).trans s63
  have s65 : ink x k 11664 6704=0 := (even x k 5832 3352).trans s64
  exact (by decide : 1≠0) (s31.symm.trans s65)
private theorem row172 (k : Nat) (h : Island (288*k+172)) : Reach k := by
  apply Classical.byContradiction
  intro no
  let x := 288*k+172
  obtain ⟨l,r,m⟩ := seed k 172 h
  have s1 : ink x k 576 346=0 := (even x k 288 173).trans r
  have s2 : ink x k 1152 692=0 := (even x k 576 346).trans s1
  have s3 : ink x k 2304 1384=0 := (even x k 1152 692).trans s2
  have s4 : ink x k 4608 2768=0 := (even x k 2304 1384).trans s3
  have s5 : ink x k 9216 5536=0 := (even x k 4608 2768).trans s4
  have s6 : ink x k 18432 11072=0 := (even x k 9216 5536).trans s5
  have s7 : ink x k 12288 7381=0 := (odd x k 6144 3690).trans s6
  have s8 : ink x k 24576 14762=0 := (even x k 12288 7381).trans s7
  have s9 : ink x k 16384 9841=0 := (odd x k 8192 4920).trans s8
  have s11 : ink x k 864 518=1 := (odd x k 288 172).symm.trans m
  have s12 : ink x k 432 259=1 := (even x k 432 259).symm.trans s11
  have s13 : ink x k 648 389=1 := (odd x k 216 129).symm.trans s12
  have s14 : ink x k 972 584=1 := (odd x k 324 194).symm.trans s13
  have s15 : ink x k 1944 1168=1 := (even x k 972 584).trans s14
  have s16 : ink x k 3888 2336=1 := (even x k 1944 1168).trans s15
  have s17 : ink x k 7776 4672=1 := (even x k 3888 2336).trans s16
  have s18 : ink x k 15552 9344=1 := (even x k 7776 4672).trans s17
  have s19 : ink x k 10368 6229=1 := (odd x k 5184 3114).trans s18
  have s20 : ink x k 20736 12458=1 := (even x k 10368 6229).trans s19
  have s21 : ink x k 13824 8305=1 := (odd x k 6912 4152).trans s20
  have s22 : ink x k 27648 16610=1 := (even x k 13824 8305).trans s21
  have s23 : ink x k 18432 11073=1 := (odd x k 9216 5536).trans s22
  have s24 : ink x k 9216 5537=1 := IslandRules.right (law x k 9216 5536 no (by decide)) s23 s5 (by decide)
  have s25 : ink x k 6144 3691=1 := (odd x k 3072 1845).trans s24
  have s26 : ink x k 12288 7382=1 := (even x k 6144 3691).trans s25
  have s27 : ink x k 8192 4921=1 := (odd x k 4096 2460).trans s26
  have s28 : ink x k 8192 4920=0 := IslandRules.left (law x k 8192 4920 no (by decide)) s9 s27 (by decide)
  have s29 : ink x k 4096 2460=0 := (even x k 4096 2460).symm.trans s28
  have s30 : ink x k 1296 778=1 := (even x k 648 389).trans s13
  have s31 : ink x k 2592 1556=1 := (even x k 1296 778).trans s30
  have s32 : ink x k 5184 3112=1 := (even x k 2592 1556).trans s31
  have s33 : ink x k 10368 6224=1 := (even x k 5184 3112).trans s32
  have s34 : ink x k 20736 12448=1 := (even x k 10368 6224).trans s33
  have s35 : ink x k 41472 24896=1 := (even x k 20736 12448).trans s34
  have s36 : ink x k 27648 16597=1 := (odd x k 13824 8298).trans s35
  have s37 : ink x k 55296 33194=1 := (even x k 27648 16597).trans s36
  have s38 : ink x k 36864 22129=1 := (odd x k 18432 11064).trans s37
  have s39 : ink x k 73728 44258=1 := (even x k 36864 22129).trans s38
  have s40 : ink x k 49152 29505=1 := (odd x k 24576 14752).trans s39
  have s41 : ink x k 768 461=0 := (odd x k 384 230).trans s2
  have s42 : ink x k 1536 922=0 := (even x k 768 461).trans s41
  have s43 : ink x k 3072 1844=0 := (even x k 1536 922).trans s42
  have s44 : ink x k 6144 3688=0 := (even x k 3072 1844).trans s43
  have s45 : ink x k 12288 7376=0 := (even x k 6144 3688).trans s44
  have s46 : ink x k 24576 14752=0 := (even x k 12288 7376).trans s45
  have s47 : ink x k 24576 14753=1 := IslandRules.right (law x k 24576 14752 no (by decide)) s40 s46 (by decide)
  have s48 : ink x k 12288 7377=1 := IslandRules.right (law x k 12288 7376 no (by decide)) s47 s45 (by decide)
  have s49 : ink x k 6144 3689=1 := IslandRules.right (law x k 6144 3688 no (by decide)) s48 s44 (by decide)
  have s50 : ink x k 4096 2459=1 := (odd x k 2048 1229).trans s49
  have s51 : ink x k 2048 1229=0 := (odd x k 1024 614).trans s43
  have s52 : ink x k 2048 1230=1 := IslandRules.right (law x k 2048 1229 no (by decide)) s50 s51 (by decide)
  have s53 : ink x k 4096 2460=1 := (even x k 2048 1230).trans s52
  exact (by decide : 0≠1) (s29.symm.trans s53)
private theorem row180 (k : Nat) (h : Island (288*k+180)) : Reach k := by
  apply Classical.byContradiction
  intro no
  let x := 288*k+180
  obtain ⟨l,r,m⟩ := seed k 180 h
  have s1 : ink x k 1152 722=1 := (even x k 576 361).trans m
  have s2 : ink x k 768 481=1 := (odd x k 384 240).trans s1
  have s4 : ink x k 576 362=0 := (even x k 288 181).trans r
  have s5 : ink x k 384 241=0 := (odd x k 192 120).trans s4
  have s6 : ink x k 384 240=1 := IslandRules.left (law x k 384 240 no (by decide)) s2 s5 (by decide)
  have s7 : ink x k 192 120=1 := (even x k 192 120).symm.trans s6
  have s8 : ink x k 96 60=1 := (even x k 96 60).symm.trans s7
  have s9 : ink x k 48 30=1 := (even x k 48 30).symm.trans s8
  have s10 : ink x k 24 15=1 := (even x k 24 15).symm.trans s9
  have s11 : ink x k 36 23=1 := (odd x k 12 7).symm.trans s10
  have s12 : ink x k 72 46=1 := (even x k 36 23).trans s11
  have s13 : ink x k 144 92=1 := (even x k 72 46).trans s12
  have s14 : ink x k 768 482=0 := (even x k 384 241).trans s5
  have s15 : ink x k 512 321=0 := (odd x k 256 160).trans s14
  have s16 : ink x k 1536 962=1 := (even x k 768 481).trans s2
  have s17 : ink x k 1024 641=1 := (odd x k 512 320).trans s16
  have s18 : ink x k 512 320=1 := IslandRules.left (law x k 512 320 no (by decide)) s17 s15 (by decide)
  have s19 : ink x k 256 160=1 := (even x k 256 160).symm.trans s18
  have s20 : ink x k 256 161=0 := IslandRules.right (law x k 256 160 no (by decide)) s15 s19 (by decide)
  have s21 : ink x k 128 80=1 := (even x k 128 80).symm.trans s19
  have s22 : ink x k 128 81=0 := IslandRules.right (law x k 128 80 no (by decide)) s20 s21 (by decide)
  have s23 : ink x k 192 122=0 := (odd x k 64 40).symm.trans s22
  have s24 : ink x k 96 61=0 := (even x k 96 61).symm.trans s23
  have s25 : ink x k 144 92=0 := (odd x k 48 30).symm.trans s24
  exact (by decide : 1≠0) (s13.symm.trans s25)
private theorem row188 (k : Nat) (h : Island (288*k+188)) : Reach k := by
  apply Classical.byContradiction
  intro no
  let x := 288*k+188
  obtain ⟨l,r,m⟩ := seed k 188 h
  have s1 : ink x k 432 284=0 := (odd x k 144 94).symm.trans r
  have s2 : ink x k 864 568=0 := (even x k 432 284).trans s1
  have s3 : ink x k 1728 1136=0 := (even x k 864 568).trans s2
  have s4 : ink x k 1152 757=0 := (odd x k 576 378).trans s3
  have s5 : ink x k 2304 1514=0 := (even x k 1152 757).trans s4
  have s6 : ink x k 1536 1009=0 := (odd x k 768 504).trans s5
  have s7 : ink x k 3072 2018=0 := (even x k 1536 1009).trans s6
  have s8 : ink x k 2048 1345=0 := (odd x k 1024 672).trans s7
  have s10 : ink x k 384 251=1 := (odd x k 192 125).trans m
  have s11 : ink x k 256 167=1 := (odd x k 128 83).trans s10
  have s13 : ink x k 192 125=0 := (odd x k 96 62).trans l
  have s14 : ink x k 128 83=0 := (odd x k 64 41).trans s13
  have s15 : ink x k 128 84=1 := IslandRules.right (law x k 128 83 no (by decide)) s11 s14 (by decide)
  have s16 : ink x k 256 168=1 := (even x k 128 84).trans s15
  have s17 : ink x k 512 336=1 := (even x k 256 168).trans s16
  have s18 : ink x k 1024 672=1 := (even x k 512 336).trans s17
  have s19 : ink x k 1024 673=0 := IslandRules.right (law x k 1024 672 no (by decide)) s8 s18 (by decide)
  have s20 : ink x k 192 126=1 := IslandRules.right (law x k 192 125 no (by decide)) s10 s13 (by decide)
  have s21 : ink x k 96 63=1 := (even x k 96 63).symm.trans s20
  have s22 : ink x k 144 95=1 := (odd x k 48 31).symm.trans s21
  have s23 : ink x k 288 190=1 := (even x k 144 95).trans s22
  have s24 : ink x k 576 380=1 := (even x k 288 190).trans s23
  have s25 : ink x k 384 253=1 := (odd x k 192 126).trans s24
  have s26 : ink x k 768 506=1 := (even x k 384 253).trans s25
  have s27 : ink x k 512 337=1 := (odd x k 256 168).trans s26
  have s28 : ink x k 1024 673=1 := IslandRules.mid (law x k 512 336 no (by decide)) s17 s27
  exact (by decide : 0≠1) (s19.symm.trans s28)
private theorem row196 (k : Nat) (h : Island (288*k+196)) : Reach k := by
  apply Classical.byContradiction
  intro no
  let x := 288*k+196
  obtain ⟨l,r,m⟩ := seed k 196 h
  have s1 : ink x k 864 590=1 := (odd x k 288 196).symm.trans m
  have s2 : ink x k 432 295=1 := (even x k 432 295).symm.trans s1
  have s3 : ink x k 648 443=1 := (odd x k 216 147).symm.trans s2
  have s4 : ink x k 972 665=1 := (odd x k 324 221).symm.trans s3
  have s5 : ink x k 1944 1330=1 := (even x k 972 665).trans s4
  have s6 : ink x k 3888 2660=1 := (even x k 1944 1330).trans s5
  have s7 : ink x k 7776 5320=1 := (even x k 3888 2660).trans s6
  have s8 : ink x k 15552 10640=1 := (even x k 7776 5320).trans s7
  have s9 : ink x k 10368 7093=1 := (odd x k 5184 3546).trans s8
  have s10 : ink x k 20736 14186=1 := (even x k 10368 7093).trans s9
  have s11 : ink x k 13824 9457=1 := (odd x k 6912 4728).trans s10
  have s12 : ink x k 27648 18914=1 := (even x k 13824 9457).trans s11
  have s13 : ink x k 18432 12609=1 := (odd x k 9216 6304).trans s12
  have s15 : ink x k 576 394=0 := (even x k 288 197).trans r
  have s16 : ink x k 1152 788=0 := (even x k 576 394).trans s15
  have s17 : ink x k 2304 1576=0 := (even x k 1152 788).trans s16
  have s18 : ink x k 4608 3152=0 := (even x k 2304 1576).trans s17
  have s19 : ink x k 9216 6304=0 := (even x k 4608 3152).trans s18
  have s20 : ink x k 9216 6305=1 := IslandRules.right (law x k 9216 6304 no (by decide)) s13 s19 (by decide)
  have s21 : ink x k 3072 2101=0 := (odd x k 1536 1050).trans s18
  have s22 : ink x k 6144 4202=0 := (even x k 3072 2101).trans s21
  have s23 : ink x k 4096 2801=0 := (odd x k 2048 1400).trans s22
  have s24 : ink x k 1728 1180=1 := (even x k 864 590).trans s1
  have s25 : ink x k 3456 2360=1 := (even x k 1728 1180).trans s24
  have s26 : ink x k 2304 1573=1 := (odd x k 1152 786).trans s25
  have s27 : ink x k 4608 3146=1 := (even x k 2304 1573).trans s26
  have s28 : ink x k 3072 2097=1 := (odd x k 1536 1048).trans s27
  have s29 : ink x k 192 131=0 := (odd x k 96 65).trans r
  have s30 : ink x k 384 262=0 := (even x k 192 131).trans s29
  have s31 : ink x k 768 524=0 := (even x k 384 262).trans s30
  have s32 : ink x k 1536 1048=0 := (even x k 768 524).trans s31
  have s33 : ink x k 1536 1049=1 := IslandRules.right (law x k 1536 1048 no (by decide)) s28 s32 (by decide)
  have s34 : ink x k 1024 699=1 := (odd x k 512 349).trans s33
  have s35 : ink x k 512 349=0 := (odd x k 256 174).trans s31
  have s36 : ink x k 512 350=1 := IslandRules.right (law x k 512 349 no (by decide)) s34 s35 (by decide)
  have s37 : ink x k 1024 700=1 := (even x k 512 350).trans s36
  have s38 : ink x k 2048 1400=1 := (even x k 1024 700).trans s37
  have s39 : ink x k 2048 1401=0 := IslandRules.right (law x k 2048 1400 no (by decide)) s23 s38 (by decide)
  have s40 : ink x k 3072 2102=0 := (odd x k 1024 700).symm.trans s39
  have s41 : ink x k 6144 4203=0 := IslandRules.mid (law x k 3072 2101 no (by decide)) s21 s40
  have s42 : ink x k 9216 6305=0 := (odd x k 3072 2101).symm.trans s41
  exact (by decide : 1≠0) (s20.symm.trans s42)
private theorem row197 (k : Nat) (h : Island (288*k+197)) : Reach k := by
  apply Classical.byContradiction
  intro no
  let x := 288*k+197
  obtain ⟨l,r,m⟩ := seed k 197 h
  have s1 : ink x k 432 296=0 := (odd x k 144 98).symm.trans l
  have s2 : ink x k 864 592=0 := (even x k 432 296).trans s1
  have s3 : ink x k 1728 1184=0 := (even x k 864 592).trans s2
  have s4 : ink x k 3456 2368=0 := (even x k 1728 1184).trans s3
  have s5 : ink x k 6912 4736=0 := (even x k 3456 2368).trans s4
  have s6 : ink x k 4608 3157=0 := (odd x k 2304 1578).trans s5
  have s7 : ink x k 9216 6314=0 := (even x k 4608 3157).trans s6
  have s8 : ink x k 6144 4209=0 := (odd x k 3072 2104).trans s7
  have s10 : ink x k 384 263=1 := (odd x k 192 131).trans m
  have s11 : ink x k 768 526=1 := (even x k 384 263).trans s10
  have s12 : ink x k 1536 1052=1 := (even x k 768 526).trans s11
  have s13 : ink x k 3072 2104=1 := (even x k 1536 1052).trans s12
  have s14 : ink x k 1024 701=1 := (odd x k 512 350).trans s12
  have s15 : ink x k 256 175=1 := (odd x k 128 87).trans s10
  have s16 : ink x k 192 131=0 := (odd x k 96 65).trans l
  have s17 : ink x k 128 87=0 := (odd x k 64 43).trans s16
  have s18 : ink x k 128 88=1 := IslandRules.right (law x k 128 87 no (by decide)) s15 s17 (by decide)
  have s19 : ink x k 256 176=1 := (even x k 128 88).trans s18
  have s20 : ink x k 512 351=1 := IslandRules.mid (law x k 256 175 no (by decide)) s15 s19
  have s21 : ink x k 1024 702=1 := (even x k 512 351).trans s20
  have s22 : ink x k 2048 1403=1 := IslandRules.mid (law x k 1024 701 no (by decide)) s14 s21
  have s23 : ink x k 3072 2105=1 := (odd x k 1024 701).symm.trans s22
  have s24 : ink x k 6144 4209=1 := IslandRules.mid (law x k 3072 2104 no (by decide)) s13 s23
  exact (by decide : 0≠1) (s8.symm.trans s24)
private theorem row204 (k : Nat) (h : Island (288*k+204)) : Reach k := by
  apply Classical.byContradiction
  intro no
  let x := 288*k+204
  obtain ⟨l,r,m⟩ := seed k 204 h
  have s1 : ink x k 576 410=0 := (even x k 288 205).trans r
  have s2 : ink x k 384 273=0 := (odd x k 192 136).trans s1
  have s4 : ink x k 1152 818=1 := (even x k 576 409).trans m
  have s5 : ink x k 768 545=1 := (odd x k 384 272).trans s4
  have s6 : ink x k 384 272=1 := IslandRules.left (law x k 384 272 no (by decide)) s5 s2 (by decide)
  have s7 : ink x k 192 136=1 := (even x k 192 136).symm.trans s6
  have s8 : ink x k 192 137=0 := IslandRules.right (law x k 192 136 no (by decide)) s2 s7 (by decide)
  have s9 : ink x k 128 91=0 := (odd x k 64 45).trans s8
  have s10 : ink x k 96 68=1 := (even x k 96 68).symm.trans s7
  have s11 : ink x k 64 45=1 := (odd x k 32 22).trans s10
  have s12 : ink x k 64 46=0 := IslandRules.right (law x k 64 45 no (by decide)) s9 s11 (by decide)
  have s13 : ink x k 32 23=0 := (even x k 32 23).symm.trans s12
  have s14 : ink x k 48 35=0 := (odd x k 16 11).symm.trans s13
  have s15 : ink x k 72 53=0 := (odd x k 24 17).symm.trans s14
  have s16 : ink x k 108 80=0 := (odd x k 36 26).symm.trans s15
  have s17 : ink x k 48 34=1 := (even x k 48 34).symm.trans s10
  have s18 : ink x k 24 17=1 := (even x k 24 17).symm.trans s17
  have s19 : ink x k 36 26=1 := (odd x k 12 8).symm.trans s18
  have s20 : ink x k 18 13=1 := (even x k 18 13).symm.trans s19
  have s21 : ink x k 27 20=1 := (odd x k 9 6).symm.trans s20
  have s22 : ink x k 54 40=1 := (even x k 27 20).trans s21
  have s23 : ink x k 108 80=1 := (even x k 54 40).trans s22
  exact (by decide : 0≠1) (s16.symm.trans s23)
private theorem row212 (k : Nat) (h : Island (288*k+212)) : Reach k := by
  apply Classical.byContradiction
  intro no
  let x := 288*k+212
  obtain ⟨l,r,m⟩ := seed k 212 h
  have s1 : ink x k 384 283=1 := (odd x k 192 141).trans m
  have s3 : ink x k 192 141=0 := (odd x k 96 70).trans l
  have s4 : ink x k 192 142=1 := IslandRules.right (law x k 192 141 no (by decide)) s1 s3 (by decide)
  have s5 : ink x k 96 71=1 := (even x k 96 71).symm.trans s4
  have s6 : ink x k 64 47=1 := (odd x k 32 23).trans s5
  have s7 : ink x k 128 94=1 := (even x k 64 47).trans s6
  have s8 : ink x k 256 188=1 := (even x k 128 94).trans s7
  have s9 : ink x k 576 424=0 := (even x k 288 212).trans l
  have s10 : ink x k 1152 848=0 := (even x k 576 424).trans s9
  have s11 : ink x k 768 565=0 := (odd x k 384 282).trans s10
  have s12 : ink x k 1536 1130=0 := (even x k 768 565).trans s11
  have s13 : ink x k 1024 753=0 := (odd x k 512 376).trans s12
  have s14 : ink x k 768 566=1 := (even x k 384 283).trans s1
  have s15 : ink x k 512 377=1 := (odd x k 256 188).trans s14
  have s16 : ink x k 512 376=0 := IslandRules.left (law x k 512 376 no (by decide)) s13 s15 (by decide)
  have s17 : ink x k 256 188=0 := (even x k 256 188).symm.trans s16
  exact (by decide : 1≠0) (s8.symm.trans s17)
private theorem row220 (k : Nat) (h : Island (288*k+220)) : Reach k := by
  apply Classical.byContradiction
  intro no
  let x := 288*k+220
  obtain ⟨l,r,m⟩ := seed k 220 h
  have s1 : ink x k 864 662=1 := (odd x k 288 220).symm.trans m
  have s2 : ink x k 432 331=1 := (even x k 432 331).symm.trans s1
  have s3 : ink x k 648 497=1 := (odd x k 216 165).symm.trans s2
  have s4 : ink x k 972 746=1 := (odd x k 324 248).symm.trans s3
  have s5 : ink x k 1944 1492=1 := (even x k 972 746).trans s4
  have s6 : ink x k 3888 2984=1 := (even x k 1944 1492).trans s5
  have s7 : ink x k 7776 5968=1 := (even x k 3888 2984).trans s6
  have s8 : ink x k 15552 11936=1 := (even x k 7776 5968).trans s7
  have s9 : ink x k 10368 7957=1 := (odd x k 5184 3978).trans s8
  have s10 : ink x k 20736 15914=1 := (even x k 10368 7957).trans s9
  have s11 : ink x k 13824 10609=1 := (odd x k 6912 5304).trans s10
  have s12 : ink x k 27648 21218=1 := (even x k 13824 10609).trans s11
  have s13 : ink x k 18432 14145=1 := (odd x k 9216 7072).trans s12
  have s15 : ink x k 576 442=0 := (even x k 288 221).trans r
  have s16 : ink x k 1152 884=0 := (even x k 576 442).trans s15
  have s17 : ink x k 2304 1768=0 := (even x k 1152 884).trans s16
  have s18 : ink x k 4608 3536=0 := (even x k 2304 1768).trans s17
  have s19 : ink x k 9216 7072=0 := (even x k 4608 3536).trans s18
  have s20 : ink x k 9216 7073=1 := IslandRules.right (law x k 9216 7072 no (by decide)) s13 s19 (by decide)
  have s21 : ink x k 6144 4715=1 := (odd x k 3072 2357).trans s20
  have s22 : ink x k 3072 2357=0 := (odd x k 1536 1178).trans s18
  have s23 : ink x k 2048 1571=0 := (odd x k 1024 785).trans s22
  have s24 : ink x k 768 589=0 := (odd x k 384 294).trans s16
  have s25 : ink x k 1536 1178=0 := (even x k 768 589).trans s24
  have s26 : ink x k 1024 785=0 := (odd x k 512 392).trans s25
  have s27 : ink x k 1728 1324=1 := (even x k 864 662).trans s1
  have s28 : ink x k 3456 2648=1 := (even x k 1728 1324).trans s27
  have s29 : ink x k 2304 1765=1 := (odd x k 1152 882).trans s28
  have s30 : ink x k 4608 3530=1 := (even x k 2304 1765).trans s29
  have s31 : ink x k 3072 2353=1 := (odd x k 1536 1176).trans s30
  have s32 : ink x k 192 147=0 := (odd x k 96 73).trans r
  have s33 : ink x k 384 294=0 := (even x k 192 147).trans s32
  have s34 : ink x k 768 588=0 := (even x k 384 294).trans s33
  have s35 : ink x k 1536 1176=0 := (even x k 768 588).trans s34
  have s36 : ink x k 1536 1177=1 := IslandRules.right (law x k 1536 1176 no (by decide)) s31 s35 (by decide)
  have s37 : ink x k 3072 2354=1 := (even x k 1536 1177).trans s36
  have s38 : ink x k 2048 1569=1 := (odd x k 1024 784).trans s37
  have s39 : ink x k 1024 784=1 := IslandRules.left (law x k 1024 784 no (by decide)) s38 s26 (by decide)
  have s40 : ink x k 512 392=1 := (even x k 512 392).symm.trans s39
  have s41 : ink x k 512 393=0 := IslandRules.right (law x k 512 392 no (by decide)) s26 s40 (by decide)
  have s42 : ink x k 1024 786=0 := (even x k 512 393).trans s41
  have s43 : ink x k 2048 1572=0 := (even x k 1024 786).trans s42
  have s44 : ink x k 4096 3143=0 := IslandRules.mid (law x k 2048 1571 no (by decide)) s23 s43
  have s45 : ink x k 6144 4715=0 := (odd x k 2048 1571).symm.trans s44
  exact (by decide : 1≠0) (s21.symm.trans s45)
private theorem row228 (k : Nat) (h : Island (288*k+228)) : Reach k := by
  apply Classical.byContradiction
  intro no
  let x := 288*k+228
  obtain ⟨l,r,m⟩ := seed k 228 h
  have s1 : ink x k 864 686=1 := (odd x k 288 228).symm.trans m
  have s2 : ink x k 432 343=1 := (even x k 432 343).symm.trans s1
  have s3 : ink x k 648 515=1 := (odd x k 216 171).symm.trans s2
  have s4 : ink x k 1296 1030=1 := (even x k 648 515).trans s3
  have s5 : ink x k 2592 2060=1 := (even x k 1296 1030).trans s4
  have s6 : ink x k 1728 1373=1 := (odd x k 864 686).trans s5
  have s7 : ink x k 3456 2746=1 := (even x k 1728 1373).trans s6
  have s8 : ink x k 6912 5492=1 := (even x k 3456 2746).trans s7
  have s9 : ink x k 4608 3661=1 := (odd x k 2304 1830).trans s8
  have s10 : ink x k 9216 7322=1 := (even x k 4608 3661).trans s9
  have s12 : ink x k 576 458=0 := (even x k 288 229).trans r
  have s13 : ink x k 384 305=0 := (odd x k 192 152).trans s12
  have s14 : ink x k 768 610=0 := (even x k 384 305).trans s13
  have s15 : ink x k 1536 1220=0 := (even x k 768 610).trans s14
  have s16 : ink x k 3072 2440=0 := (even x k 1536 1220).trans s15
  have s17 : ink x k 1024 813=0 := (odd x k 512 406).trans s15
  have s18 : ink x k 432 344=0 := (odd x k 144 114).symm.trans r
  have s19 : ink x k 864 688=0 := (even x k 432 344).trans s18
  have s20 : ink x k 1728 1376=0 := (even x k 864 688).trans s19
  have s21 : ink x k 1152 917=0 := (odd x k 576 458).trans s20
  have s22 : ink x k 768 611=0 := (odd x k 384 305).trans s21
  have s23 : ink x k 512 407=0 := (odd x k 256 203).trans s22
  have s24 : ink x k 1024 814=0 := (even x k 512 407).trans s23
  have s25 : ink x k 2048 1627=0 := IslandRules.mid (law x k 1024 813 no (by decide)) s17 s24
  have s26 : ink x k 3072 2441=0 := (odd x k 1024 813).symm.trans s25
  have s27 : ink x k 6144 4881=0 := IslandRules.mid (law x k 3072 2440 no (by decide)) s16 s26
  have s28 : ink x k 9216 7322=0 := (odd x k 3072 2440).symm.trans s27
  exact (by decide : 1≠0) (s10.symm.trans s28)
private theorem row229 (k : Nat) (h : Island (288*k+229)) : Reach k := by
  apply Classical.byContradiction
  intro no
  let x := 288*k+229
  obtain ⟨l,r,m⟩ := seed k 229 h
  have s1 : ink x k 864 689=1 := (odd x k 288 229).symm.trans m
  have s2 : ink x k 1728 1378=1 := (even x k 864 689).trans s1
  have s3 : ink x k 3456 2756=1 := (even x k 1728 1378).trans s2
  have s4 : ink x k 2304 1837=1 := (odd x k 1152 918).trans s3
  have s5 : ink x k 4608 3674=1 := (even x k 2304 1837).trans s4
  have s6 : ink x k 3072 2449=1 := (odd x k 1536 1224).trans s5
  have s8 : ink x k 192 153=0 := (odd x k 96 76).trans r
  have s9 : ink x k 384 306=0 := (even x k 192 153).trans s8
  have s10 : ink x k 768 612=0 := (even x k 384 306).trans s9
  have s11 : ink x k 1536 1224=0 := (even x k 768 612).trans s10
  have s12 : ink x k 1536 1225=1 := IslandRules.right (law x k 1536 1224 no (by decide)) s6 s11 (by decide)
  have s13 : ink x k 3072 2450=1 := (even x k 1536 1225).trans s12
  have s14 : ink x k 2048 1633=1 := (odd x k 1024 816).trans s13
  have s15 : ink x k 576 460=0 := (even x k 288 230).trans r
  have s16 : ink x k 1152 920=0 := (even x k 576 460).trans s15
  have s17 : ink x k 768 613=0 := (odd x k 384 306).trans s16
  have s18 : ink x k 1536 1226=0 := (even x k 768 613).trans s17
  have s19 : ink x k 1024 817=0 := (odd x k 512 408).trans s18
  have s20 : ink x k 1024 816=1 := IslandRules.left (law x k 1024 816 no (by decide)) s14 s19 (by decide)
  have s21 : ink x k 2048 1632=1 := (even x k 1024 816).trans s20
  have s22 : ink x k 4096 3264=1 := (even x k 2048 1632).trans s21
  have s23 : ink x k 8192 6528=1 := (even x k 4096 3264).trans s22
  have s24 : ink x k 16384 13056=1 := (even x k 8192 6528).trans s23
  have s25 : ink x k 32768 26112=1 := (even x k 16384 13056).trans s24
  have s26 : ink x k 6144 4898=1 := (even x k 3072 2449).trans s6
  have s27 : ink x k 4096 3265=1 := (odd x k 2048 1632).trans s26
  have s28 : ink x k 8192 6529=1 := IslandRules.mid (law x k 4096 3264 no (by decide)) s22 s27
  have s29 : ink x k 16384 13057=1 := IslandRules.mid (law x k 8192 6528 no (by decide)) s23 s28
  have s30 : ink x k 32768 26113=1 := IslandRules.mid (law x k 16384 13056 no (by decide)) s24 s29
  have s31 : ink x k 65536 52225=1 := IslandRules.mid (law x k 32768 26112 no (by decide)) s25 s30
  have s32 : ink x k 98304 78338=1 := (odd x k 32768 26112).symm.trans s31
  have s33 : ink x k 49152 39169=1 := (even x k 49152 39169).symm.trans s32
  have s34 : ink x k 73728 58754=1 := (odd x k 24576 19584).symm.trans s33
  have s35 : ink x k 36864 29377=1 := (even x k 36864 29377).symm.trans s34
  have s37 : ink x k 576 458=0 := (even x k 288 229).trans l
  have s38 : ink x k 384 305=0 := (odd x k 192 152).trans s37
  have s39 : ink x k 768 611=0 := IslandRules.mid (law x k 384 305 no (by decide)) s38 s9
  have s40 : ink x k 1536 1223=0 := IslandRules.mid (law x k 768 611 no (by decide)) s39 s10
  have s41 : ink x k 2304 1835=0 := (odd x k 768 611).symm.trans s40
  have s42 : ink x k 3456 2753=0 := (odd x k 1152 917).symm.trans s41
  have s43 : ink x k 5184 4130=0 := (odd x k 1728 1376).symm.trans s42
  have s44 : ink x k 2592 2065=0 := (even x k 2592 2065).symm.trans s43
  have s45 : ink x k 3888 3098=0 := (odd x k 1296 1032).symm.trans s44
  have s46 : ink x k 1944 1549=0 := (even x k 1944 1549).symm.trans s45
  have s47 : ink x k 2916 2324=0 := (odd x k 972 774).symm.trans s46
  have s48 : ink x k 5832 4648=0 := (even x k 2916 2324).trans s47
  have s49 : ink x k 11664 9296=0 := (even x k 5832 4648).trans s48
  have s50 : ink x k 7776 6197=0 := (odd x k 3888 3098).trans s49
  have s51 : ink x k 15552 12394=0 := (even x k 7776 6197).trans s50
  have s52 : ink x k 31104 24788=0 := (even x k 15552 12394).trans s51
  have s53 : ink x k 20736 16525=0 := (odd x k 10368 8262).trans s52
  have s54 : ink x k 41472 33050=0 := (even x k 20736 16525).trans s53
  have s55 : ink x k 27648 22033=0 := (odd x k 13824 11016).trans s54
  have s56 : ink x k 55296 44066=0 := (even x k 27648 22033).trans s55
  have s57 : ink x k 36864 29377=0 := (odd x k 18432 14688).trans s56
  exact (by decide : 1≠0) (s35.symm.trans s57)
private theorem row236 (k : Nat) (h : Island (288*k+236)) : Reach k := by
  apply Classical.byContradiction
  intro no
  let x := 288*k+236
  obtain ⟨l,r,m⟩ := seed k 236 h
  have s1 : ink x k 384 315=1 := (odd x k 192 157).trans m
  have s3 : ink x k 192 157=0 := (odd x k 96 78).trans l
  have s4 : ink x k 192 158=1 := IslandRules.right (law x k 192 157 no (by decide)) s1 s3 (by decide)
  have s5 : ink x k 96 79=1 := (even x k 96 79).symm.trans s4
  have s6 : ink x k 144 119=1 := (odd x k 48 39).symm.trans s5
  have s7 : ink x k 216 179=1 := (odd x k 72 59).symm.trans s6
  have s8 : ink x k 432 358=1 := (even x k 216 179).trans s7
  have s9 : ink x k 864 716=1 := (even x k 432 358).trans s8
  have s10 : ink x k 1728 1432=1 := (even x k 864 716).trans s9
  have s11 : ink x k 3456 2864=1 := (even x k 1728 1432).trans s10
  have s12 : ink x k 2304 1909=1 := (odd x k 1152 954).trans s11
  have s13 : ink x k 4608 3818=1 := (even x k 2304 1909).trans s12
  have s14 : ink x k 3072 2545=1 := (odd x k 1536 1272).trans s13
  have s15 : ink x k 6144 5090=1 := (even x k 3072 2545).trans s14
  have s16 : ink x k 4096 3393=1 := (odd x k 2048 1696).trans s15
  have s17 : ink x k 384 314=0 := (even x k 192 157).trans s3
  have s18 : ink x k 256 209=0 := (odd x k 128 104).trans s17
  have s19 : ink x k 128 105=1 := (odd x k 64 52).trans s4
  have s20 : ink x k 128 104=0 := IslandRules.left (law x k 128 104 no (by decide)) s18 s19 (by decide)
  have s21 : ink x k 64 52=0 := (even x k 64 52).symm.trans s20
  have s22 : ink x k 32 26=0 := (even x k 32 26).symm.trans s21
  have s23 : ink x k 16 13=0 := (even x k 16 13).symm.trans s22
  have s24 : ink x k 24 20=0 := (odd x k 8 6).symm.trans s23
  have s25 : ink x k 48 40=0 := (even x k 24 20).trans s24
  have s26 : ink x k 96 80=0 := (even x k 48 40).trans s25
  have s27 : ink x k 64 53=0 := (odd x k 32 26).trans s26
  have s28 : ink x k 128 106=0 := (even x k 64 53).trans s27
  have s29 : ink x k 256 212=0 := (even x k 128 106).trans s28
  have s30 : ink x k 512 424=0 := (even x k 256 212).trans s29
  have s31 : ink x k 1024 848=0 := (even x k 512 424).trans s30
  have s32 : ink x k 2048 1696=0 := (even x k 1024 848).trans s31
  have s33 : ink x k 2048 1697=1 := IslandRules.right (law x k 2048 1696 no (by decide)) s16 s32 (by decide)
  have s34 : ink x k 1024 849=1 := IslandRules.right (law x k 1024 848 no (by decide)) s33 s31 (by decide)
  have s35 : ink x k 144 118=0 := (even x k 144 118).symm.trans l
  have s36 : ink x k 72 59=0 := (even x k 72 59).symm.trans s35
  have s37 : ink x k 108 89=0 := (odd x k 36 29).symm.trans s36
  have s38 : ink x k 162 134=0 := (odd x k 54 44).symm.trans s37
  have s39 : ink x k 324 268=0 := (even x k 162 134).trans s38
  have s40 : ink x k 648 536=0 := (even x k 324 268).trans s39
  have s41 : ink x k 1296 1072=0 := (even x k 648 536).trans s40
  have s42 : ink x k 2592 2144=0 := (even x k 1296 1072).trans s41
  have s43 : ink x k 1728 1429=0 := (odd x k 864 714).trans s42
  have s44 : ink x k 3456 2858=0 := (even x k 1728 1429).trans s43
  have s45 : ink x k 2304 1905=0 := (odd x k 1152 952).trans s44
  have s46 : ink x k 288 238=1 := (even x k 144 119).trans s6
  have s47 : ink x k 576 476=1 := (even x k 288 238).trans s46
  have s48 : ink x k 1152 952=1 := (even x k 576 476).trans s47
  have s49 : ink x k 1152 953=0 := IslandRules.right (law x k 1152 952 no (by decide)) s45 s48 (by decide)
  have s50 : ink x k 768 635=0 := (odd x k 384 317).trans s49
  have s51 : ink x k 384 317=1 := (odd x k 192 158).trans s47
  have s52 : ink x k 384 318=0 := IslandRules.right (law x k 384 317 no (by decide)) s50 s51 (by decide)
  have s53 : ink x k 192 159=0 := (even x k 192 159).symm.trans s52
  have s54 : ink x k 192 160=0 := (even x k 96 80).trans s26
  have s55 : ink x k 384 319=0 := IslandRules.mid (law x k 192 159 no (by decide)) s53 s54
  have s56 : ink x k 768 638=0 := (even x k 384 319).trans s55
  have s57 : ink x k 512 425=0 := (odd x k 256 212).trans s56
  have s58 : ink x k 1024 849=0 := IslandRules.mid (law x k 512 424 no (by decide)) s30 s57
  exact (by decide : 1≠0) (s34.symm.trans s58)
private theorem row244 (k : Nat) (h : Island (288*k+244)) : Reach k := by
  apply Classical.byContradiction
  intro no
  let x := 288*k+244
  obtain ⟨l,r,m⟩ := seed k 244 h
  have s1 : ink x k 576 490=0 := (even x k 288 245).trans r
  have s2 : ink x k 1152 980=0 := (even x k 576 490).trans s1
  have s3 : ink x k 2304 1960=0 := (even x k 1152 980).trans s2
  have s4 : ink x k 4608 3920=0 := (even x k 2304 1960).trans s3
  have s5 : ink x k 9216 7840=0 := (even x k 4608 3920).trans s4
  have s6 : ink x k 18432 15680=0 := (even x k 9216 7840).trans s5
  have s7 : ink x k 12288 10453=0 := (odd x k 6144 5226).trans s6
  have s8 : ink x k 24576 20906=0 := (even x k 12288 10453).trans s7
  have s9 : ink x k 16384 13937=0 := (odd x k 8192 6968).trans s8
  have s11 : ink x k 864 734=1 := (odd x k 288 244).symm.trans m
  have s12 : ink x k 432 367=1 := (even x k 432 367).symm.trans s11
  have s13 : ink x k 648 551=1 := (odd x k 216 183).symm.trans s12
  have s14 : ink x k 972 827=1 := (odd x k 324 275).symm.trans s13
  have s15 : ink x k 1944 1654=1 := (even x k 972 827).trans s14
  have s16 : ink x k 3888 3308=1 := (even x k 1944 1654).trans s15
  have s17 : ink x k 7776 6616=1 := (even x k 3888 3308).trans s16
  have s18 : ink x k 15552 13232=1 := (even x k 7776 6616).trans s17
  have s19 : ink x k 10368 8821=1 := (odd x k 5184 4410).trans s18
  have s20 : ink x k 20736 17642=1 := (even x k 10368 8821).trans s19
  have s21 : ink x k 13824 11761=1 := (odd x k 6912 5880).trans s20
  have s22 : ink x k 27648 23522=1 := (even x k 13824 11761).trans s21
  have s23 : ink x k 18432 15681=1 := (odd x k 9216 7840).trans s22
  have s24 : ink x k 9216 7841=1 := IslandRules.right (law x k 9216 7840 no (by decide)) s23 s5 (by decide)
  have s25 : ink x k 6144 5227=1 := (odd x k 3072 2613).trans s24
  have s26 : ink x k 12288 10454=1 := (even x k 6144 5227).trans s25
  have s27 : ink x k 8192 6969=1 := (odd x k 4096 3484).trans s26
  have s28 : ink x k 8192 6968=0 := IslandRules.left (law x k 8192 6968 no (by decide)) s9 s27 (by decide)
  have s29 : ink x k 4096 3484=0 := (even x k 4096 3484).symm.trans s28
  have s30 : ink x k 1296 1102=1 := (even x k 648 551).trans s13
  have s31 : ink x k 2592 2204=1 := (even x k 1296 1102).trans s30
  have s32 : ink x k 5184 4408=1 := (even x k 2592 2204).trans s31
  have s33 : ink x k 10368 8816=1 := (even x k 5184 4408).trans s32
  have s34 : ink x k 20736 17632=1 := (even x k 10368 8816).trans s33
  have s35 : ink x k 41472 35264=1 := (even x k 20736 17632).trans s34
  have s36 : ink x k 27648 23509=1 := (odd x k 13824 11754).trans s35
  have s37 : ink x k 55296 47018=1 := (even x k 27648 23509).trans s36
  have s38 : ink x k 36864 31345=1 := (odd x k 18432 15672).trans s37
  have s39 : ink x k 73728 62690=1 := (even x k 36864 31345).trans s38
  have s40 : ink x k 49152 41793=1 := (odd x k 24576 20896).trans s39
  have s41 : ink x k 768 653=0 := (odd x k 384 326).trans s2
  have s42 : ink x k 1536 1306=0 := (even x k 768 653).trans s41
  have s43 : ink x k 3072 2612=0 := (even x k 1536 1306).trans s42
  have s44 : ink x k 6144 5224=0 := (even x k 3072 2612).trans s43
  have s45 : ink x k 12288 10448=0 := (even x k 6144 5224).trans s44
  have s46 : ink x k 24576 20896=0 := (even x k 12288 10448).trans s45
  have s47 : ink x k 24576 20897=1 := IslandRules.right (law x k 24576 20896 no (by decide)) s40 s46 (by decide)
  have s48 : ink x k 12288 10449=1 := IslandRules.right (law x k 12288 10448 no (by decide)) s47 s45 (by decide)
  have s49 : ink x k 6144 5225=1 := IslandRules.right (law x k 6144 5224 no (by decide)) s48 s44 (by decide)
  have s50 : ink x k 4096 3483=1 := (odd x k 2048 1741).trans s49
  have s51 : ink x k 2048 1741=0 := (odd x k 1024 870).trans s43
  have s52 : ink x k 2048 1742=1 := IslandRules.right (law x k 2048 1741 no (by decide)) s50 s51 (by decide)
  have s53 : ink x k 4096 3484=1 := (even x k 2048 1742).trans s52
  exact (by decide : 0≠1) (s29.symm.trans s53)
private theorem row252 (k : Nat) (h : Island (288*k+252)) : Reach k := by
  apply Classical.byContradiction
  intro no
  let x := 288*k+252
  obtain ⟨l,r,m⟩ := seed k 252 h
  have s1 : ink x k 1152 1010=1 := (even x k 576 505).trans m
  have s2 : ink x k 768 673=1 := (odd x k 384 336).trans s1
  have s4 : ink x k 576 506=0 := (even x k 288 253).trans r
  have s5 : ink x k 384 337=0 := (odd x k 192 168).trans s4
  have s6 : ink x k 384 336=1 := IslandRules.left (law x k 384 336 no (by decide)) s2 s5 (by decide)
  have s7 : ink x k 192 168=1 := (even x k 192 168).symm.trans s6
  have s8 : ink x k 96 84=1 := (even x k 96 84).symm.trans s7
  have s9 : ink x k 48 42=1 := (even x k 48 42).symm.trans s8
  have s10 : ink x k 24 21=1 := (even x k 24 21).symm.trans s9
  have s11 : ink x k 36 32=1 := (odd x k 12 10).symm.trans s10
  have s12 : ink x k 72 64=1 := (even x k 36 32).trans s11
  have s13 : ink x k 144 128=1 := (even x k 72 64).trans s12
  have s14 : ink x k 768 674=0 := (even x k 384 337).trans s5
  have s15 : ink x k 512 449=0 := (odd x k 256 224).trans s14
  have s16 : ink x k 1536 1346=1 := (even x k 768 673).trans s2
  have s17 : ink x k 1024 897=1 := (odd x k 512 448).trans s16
  have s18 : ink x k 512 448=1 := IslandRules.left (law x k 512 448 no (by decide)) s17 s15 (by decide)
  have s19 : ink x k 256 224=1 := (even x k 256 224).symm.trans s18
  have s20 : ink x k 256 225=0 := IslandRules.right (law x k 256 224 no (by decide)) s15 s19 (by decide)
  have s21 : ink x k 128 112=1 := (even x k 128 112).symm.trans s19
  have s22 : ink x k 128 113=0 := IslandRules.right (law x k 128 112 no (by decide)) s20 s21 (by decide)
  have s23 : ink x k 192 170=0 := (odd x k 64 56).symm.trans s22
  have s24 : ink x k 96 85=0 := (even x k 96 85).symm.trans s23
  have s25 : ink x k 144 128=0 := (odd x k 48 42).symm.trans s24
  exact (by decide : 1≠0) (s13.symm.trans s25)
private theorem row260 (k : Nat) (h : Island (288*k+260)) : Reach k := by
  apply Classical.byContradiction
  intro no
  let x := 288*k+260
  obtain ⟨l,r,m⟩ := seed k 260 h
  have s1 : ink x k 384 347=1 := (odd x k 192 173).trans m
  have s3 : ink x k 192 173=0 := (odd x k 96 86).trans l
  have s4 : ink x k 192 174=1 := IslandRules.right (law x k 192 173 no (by decide)) s1 s3 (by decide)
  have s5 : ink x k 96 87=1 := (even x k 96 87).symm.trans s4
  have s6 : ink x k 144 131=1 := (odd x k 48 43).symm.trans s5
  have s7 : ink x k 216 197=1 := (odd x k 72 65).symm.trans s6
  have s8 : ink x k 324 296=1 := (odd x k 108 98).symm.trans s7
  have s9 : ink x k 144 130=0 := (even x k 144 130).symm.trans l
  have s10 : ink x k 72 65=0 := (even x k 72 65).symm.trans s9
  have s11 : ink x k 108 98=0 := (odd x k 36 32).symm.trans s10
  have s12 : ink x k 54 49=0 := (even x k 54 49).symm.trans s11
  have s13 : ink x k 81 74=0 := (odd x k 27 24).symm.trans s12
  have s14 : ink x k 162 148=0 := (even x k 81 74).trans s13
  have s15 : ink x k 324 296=0 := (even x k 162 148).trans s14
  exact (by decide : 1≠0) (s8.symm.trans s15)
private theorem row261 (k : Nat) (h : Island (288*k+261)) : Reach k := by
  apply Classical.byContradiction
  intro no
  let x := 288*k+261
  obtain ⟨l,r,m⟩ := seed k 261 h
  have s1 : ink x k 1152 1046=1 := (even x k 576 523).trans m
  have s2 : ink x k 768 697=1 := (odd x k 384 348).trans s1
  have s3 : ink x k 1536 1394=1 := (even x k 768 697).trans s2
  have s4 : ink x k 1024 929=1 := (odd x k 512 464).trans s3
  have s6 : ink x k 576 524=0 := (even x k 288 262).trans r
  have s7 : ink x k 384 349=0 := (odd x k 192 174).trans s6
  have s8 : ink x k 768 698=0 := (even x k 384 349).trans s7
  have s9 : ink x k 512 465=0 := (odd x k 256 232).trans s8
  have s10 : ink x k 512 464=1 := IslandRules.left (law x k 512 464 no (by decide)) s4 s9 (by decide)
  have s11 : ink x k 1024 928=1 := (even x k 512 464).trans s10
  have s12 : ink x k 2048 1857=1 := IslandRules.mid (law x k 1024 928 no (by decide)) s11 s4
  have s14 : ink x k 432 392=0 := (odd x k 144 130).symm.trans l
  have s15 : ink x k 864 784=0 := (even x k 432 392).trans s14
  have s16 : ink x k 1728 1568=0 := (even x k 864 784).trans s15
  have s17 : ink x k 1152 1045=0 := (odd x k 576 522).trans s16
  have s18 : ink x k 2304 2090=0 := (even x k 1152 1045).trans s17
  have s19 : ink x k 1536 1393=0 := (odd x k 768 696).trans s18
  have s20 : ink x k 3072 2786=0 := (even x k 1536 1393).trans s19
  have s21 : ink x k 2048 1857=0 := (odd x k 1024 928).trans s20
  exact (by decide : 1≠0) (s12.symm.trans s21)
private theorem row268 (k : Nat) (h : Island (288*k+268)) : Reach k := by
  apply Classical.byContradiction
  intro no
  let x := 288*k+268
  obtain ⟨l,r,m⟩ := seed k 268 h
  have s1 : ink x k 864 806=1 := (odd x k 288 268).symm.trans m
  have s2 : ink x k 432 403=1 := (even x k 432 403).symm.trans s1
  have s3 : ink x k 648 605=1 := (odd x k 216 201).symm.trans s2
  have s4 : ink x k 972 908=1 := (odd x k 324 302).symm.trans s3
  have s5 : ink x k 1944 1816=1 := (even x k 972 908).trans s4
  have s6 : ink x k 3888 3632=1 := (even x k 1944 1816).trans s5
  have s7 : ink x k 7776 7264=1 := (even x k 3888 3632).trans s6
  have s8 : ink x k 15552 14528=1 := (even x k 7776 7264).trans s7
  have s9 : ink x k 10368 9685=1 := (odd x k 5184 4842).trans s8
  have s10 : ink x k 20736 19370=1 := (even x k 10368 9685).trans s9
  have s11 : ink x k 13824 12913=1 := (odd x k 6912 6456).trans s10
  have s12 : ink x k 27648 25826=1 := (even x k 13824 12913).trans s11
  have s13 : ink x k 18432 17217=1 := (odd x k 9216 8608).trans s12
  have s15 : ink x k 576 538=0 := (even x k 288 269).trans r
  have s16 : ink x k 1152 1076=0 := (even x k 576 538).trans s15
  have s17 : ink x k 2304 2152=0 := (even x k 1152 1076).trans s16
  have s18 : ink x k 4608 4304=0 := (even x k 2304 2152).trans s17
  have s19 : ink x k 9216 8608=0 := (even x k 4608 4304).trans s18
  have s20 : ink x k 9216 8609=1 := IslandRules.right (law x k 9216 8608 no (by decide)) s13 s19 (by decide)
  have s21 : ink x k 3072 2869=0 := (odd x k 1536 1434).trans s18
  have s22 : ink x k 6144 5738=0 := (even x k 3072 2869).trans s21
  have s23 : ink x k 4096 3825=0 := (odd x k 2048 1912).trans s22
  have s24 : ink x k 1728 1612=1 := (even x k 864 806).trans s1
  have s25 : ink x k 3456 3224=1 := (even x k 1728 1612).trans s24
  have s26 : ink x k 2304 2149=1 := (odd x k 1152 1074).trans s25
  have s27 : ink x k 4608 4298=1 := (even x k 2304 2149).trans s26
  have s28 : ink x k 3072 2865=1 := (odd x k 1536 1432).trans s27
  have s29 : ink x k 192 179=0 := (odd x k 96 89).trans r
  have s30 : ink x k 384 358=0 := (even x k 192 179).trans s29
  have s31 : ink x k 768 716=0 := (even x k 384 358).trans s30
  have s32 : ink x k 1536 1432=0 := (even x k 768 716).trans s31
  have s33 : ink x k 1536 1433=1 := IslandRules.right (law x k 1536 1432 no (by decide)) s28 s32 (by decide)
  have s34 : ink x k 1024 955=1 := (odd x k 512 477).trans s33
  have s35 : ink x k 512 477=0 := (odd x k 256 238).trans s31
  have s36 : ink x k 512 478=1 := IslandRules.right (law x k 512 477 no (by decide)) s34 s35 (by decide)
  have s37 : ink x k 1024 956=1 := (even x k 512 478).trans s36
  have s38 : ink x k 2048 1912=1 := (even x k 1024 956).trans s37
  have s39 : ink x k 2048 1913=0 := IslandRules.right (law x k 2048 1912 no (by decide)) s23 s38 (by decide)
  have s40 : ink x k 3072 2870=0 := (odd x k 1024 956).symm.trans s39
  have s41 : ink x k 6144 5739=0 := IslandRules.mid (law x k 3072 2869 no (by decide)) s21 s40
  have s42 : ink x k 9216 8609=0 := (odd x k 3072 2869).symm.trans s41
  exact (by decide : 1≠0) (s20.symm.trans s42)
private theorem row276 (k : Nat) (h : Island (288*k+276)) : Reach k := by
  apply Classical.byContradiction
  intro no
  let x := 288*k+276
  obtain ⟨l,r,m⟩ := seed k 276 h
  have s1 : ink x k 864 830=1 := (odd x k 288 276).symm.trans m
  have s2 : ink x k 432 415=1 := (even x k 432 415).symm.trans s1
  have s3 : ink x k 648 623=1 := (odd x k 216 207).symm.trans s2
  have s4 : ink x k 1296 1246=1 := (even x k 648 623).trans s3
  have s5 : ink x k 2592 2492=1 := (even x k 1296 1246).trans s4
  have s6 : ink x k 1728 1661=1 := (odd x k 864 830).trans s5
  have s7 : ink x k 3456 3322=1 := (even x k 1728 1661).trans s6
  have s8 : ink x k 6912 6644=1 := (even x k 3456 3322).trans s7
  have s9 : ink x k 4608 4429=1 := (odd x k 2304 2214).trans s8
  have s10 : ink x k 9216 8858=1 := (even x k 4608 4429).trans s9
  have s11 : ink x k 6144 5905=1 := (odd x k 3072 2952).trans s10
  have s12 : ink x k 12288 11810=1 := (even x k 6144 5905).trans s11
  have s14 : ink x k 576 554=0 := (even x k 288 277).trans r
  have s15 : ink x k 384 369=0 := (odd x k 192 184).trans s14
  have s16 : ink x k 1152 1106=1 := (even x k 576 553).trans m
  have s17 : ink x k 768 737=1 := (odd x k 384 368).trans s16
  have s18 : ink x k 384 368=1 := IslandRules.left (law x k 384 368 no (by decide)) s17 s15 (by decide)
  have s19 : ink x k 192 184=1 := (even x k 192 184).symm.trans s18
  have s20 : ink x k 192 185=0 := IslandRules.right (law x k 192 184 no (by decide)) s15 s19 (by decide)
  have s21 : ink x k 128 123=0 := (odd x k 64 61).trans s20
  have s22 : ink x k 256 246=0 := (even x k 128 123).trans s21
  have s23 : ink x k 512 492=0 := (even x k 256 246).trans s22
  have s24 : ink x k 1024 984=0 := (even x k 512 492).trans s23
  have s25 : ink x k 2048 1968=0 := (even x k 1024 984).trans s24
  have s26 : ink x k 4096 3936=0 := (even x k 2048 1968).trans s25
  have s27 : ink x k 1152 1108=0 := (even x k 576 554).trans s14
  have s28 : ink x k 2304 2216=0 := (even x k 1152 1108).trans s27
  have s29 : ink x k 1536 1477=0 := (odd x k 768 738).trans s28
  have s30 : ink x k 3072 2954=0 := (even x k 1536 1477).trans s29
  have s31 : ink x k 2048 1969=0 := (odd x k 1024 984).trans s30
  have s32 : ink x k 4096 3937=0 := IslandRules.mid (law x k 2048 1968 no (by decide)) s25 s31
  have s33 : ink x k 8192 7873=0 := IslandRules.mid (law x k 4096 3936 no (by decide)) s26 s32
  have s34 : ink x k 12288 11810=0 := (odd x k 4096 3936).symm.trans s33
  exact (by decide : 1≠0) (s12.symm.trans s34)
private theorem row284 (k : Nat) (h : Island (288*k+284)) : Reach k := by
  apply Classical.byContradiction
  intro no
  let x := 288*k+284
  obtain ⟨l,r,m⟩ := seed k 284 h
  have s1 : ink x k 384 379=1 := (odd x k 192 189).trans m
  have s3 : ink x k 192 189=0 := (odd x k 96 94).trans l
  have s4 : ink x k 192 190=1 := IslandRules.right (law x k 192 189 no (by decide)) s1 s3 (by decide)
  have s5 : ink x k 96 95=1 := (even x k 96 95).symm.trans s4
  have s6 : ink x k 64 63=1 := (odd x k 32 31).trans s5
  have s7 : ink x k 128 126=1 := (even x k 64 63).trans s6
  have s8 : ink x k 256 252=1 := (even x k 128 126).trans s7
  have s9 : ink x k 576 568=0 := (even x k 288 284).trans l
  have s10 : ink x k 1152 1136=0 := (even x k 576 568).trans s9
  have s11 : ink x k 768 757=0 := (odd x k 384 378).trans s10
  have s12 : ink x k 1536 1514=0 := (even x k 768 757).trans s11
  have s13 : ink x k 1024 1009=0 := (odd x k 512 504).trans s12
  have s14 : ink x k 768 758=1 := (even x k 384 379).trans s1
  have s15 : ink x k 512 505=1 := (odd x k 256 252).trans s14
  have s16 : ink x k 512 504=0 := IslandRules.left (law x k 512 504 no (by decide)) s13 s15 (by decide)
  have s17 : ink x k 256 252=0 := (even x k 256 252).symm.trans s16
  exact (by decide : 1≠0) (s8.symm.trans s17)
theorem rows (k b : Nat) (l : b<288) (p : b%8=4 ∨ b%32=5) (h : Island (288*k+b)) : Reach k := by
  have v : b=4 ∨ b=5 ∨ b=12 ∨ b=20 ∨ b=28 ∨ b=36 ∨ b=37 ∨ b=44 ∨ b=52 ∨ b=60 ∨ b=68 ∨ b=69 ∨ b=76 ∨ b=84 ∨ b=92 ∨ b=100 ∨ b=101 ∨ b=108 ∨ b=116 ∨ b=124 ∨ b=132 ∨ b=133 ∨ b=140 ∨ b=148 ∨ b=156 ∨ b=164 ∨ b=165 ∨ b=172 ∨ b=180 ∨ b=188 ∨ b=196 ∨ b=197 ∨ b=204 ∨ b=212 ∨ b=220 ∨ b=228 ∨ b=229 ∨ b=236 ∨ b=244 ∨ b=252 ∨ b=260 ∨ b=261 ∨ b=268 ∨ b=276 ∨ b=284 := by omega
  rcases v with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact row4 k h
  · exact row5 k h
  · exact row12 k h
  · exact row20 k h
  · exact row28 k h
  · exact row36 k h
  · exact row37 k h
  · exact row44 k h
  · exact row52 k h
  · exact row60 k h
  · exact row68 k h
  · exact row69 k h
  · exact row76 k h
  · exact row84 k h
  · exact row92 k h
  · exact row100 k h
  · exact row101 k h
  · exact row108 k h
  · exact row116 k h
  · exact row124 k h
  · exact row132 k h
  · exact row133 k h
  · exact row140 k h
  · exact row148 k h
  · exact row156 k h
  · exact row164 k h
  · exact row165 k h
  · exact row172 k h
  · exact row180 k h
  · exact row188 k h
  · exact row196 k h
  · exact row197 k h
  · exact row204 k h
  · exact row212 k h
  · exact row220 k h
  · exact row228 k h
  · exact row229 k h
  · exact row236 k h
  · exact row244 k h
  · exact row252 k h
  · exact row260 k h
  · exact row261 k h
  · exact row268 k h
  · exact row276 k h
  · exact row284 k h
#print axioms rows
end IslandCert
