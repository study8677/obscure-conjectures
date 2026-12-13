import FastProof205_1
import FastProof205_2
import FastProof205_3
import FastProof205_4
import FastProof205_5
import FastProof205_6
import FastProof205_7
import FastProof205_8
import FastProof205_9
import FastProof205_10
import FastProof205_11
import FastProof205_12
import FastProof205_13
import FastProof205_14
import FastProof205_15
import FastProof205_16
import FastProof205_17
import FastProof205_18
import FastProof205_19
import FastProof205_20
import FastProof205_21
import FastProof205_22
import FastProof205_23
import FastProof205_24
import FastProof205_25
import FastProof205_26
import FastProof205_27
import FastProof205_28
import FastProof205_29
import FastProof205_30
import FastProof205_31
import FastProof205_32
import FastProof205_33
import FastProof205_34
import FastProof205_35
import FastProof205_36
import FastProof205_37
import FastProof205_38
import FastProof205_39
import FastProof205_40
import FastProof205_41
import FastProof205_42
import FastProof205_43
import FastProof205_44
import FastProof205_45
import FastProof205_46
import FastProof205_47
import FastProof205_48
import FastProof205_49
import FastProof205_50
import FastProof205_51
import FastProof205_52
import FastProof205_53
import FastProof205_54
import FastProof205_55
import FastProof205_56
import FastProof205_57
import FastProof205_58
import FastProof205_59
import FastProof205_60
import FastProof205_61
import FastProof205_62
import FastProof205_63
import FastProof205_64
import FastProof205_65
import FastProof205_66
import FastProof205_67
import FastProof205_68
import FastProof205_69
import FastProof205_70
import FastProof205_71
import FastProof205_72
import FastProof205_73
import FastProof205_74
import FastProof205_75
import FastProof205_76
import FastProof205_77
import FastProof205_78
import FastProof205_79
import FastProof205_80
import FastProof205_81
import FastProof205_82
import FastProof205_83
import FastProof205_84
import FastProof205_85
import FastProof205_86
import FastProof205_87
import FastProof205_88
import FastProof205_89
import FastProof205_90
import FastProof205_91
import FastProof205_92
import FastProof205_93
import FastProof205_94
import FastProof205_95
import FastProof205_96
import FastProof205_97
import FastProof205_98
import FastProof205_99
import FastProof205_100
import FastProof205_101

namespace A359009.FastOrder205
open Lean.Grind Std A401089 ComplexPair OrderedRing OrderedCircle SupportFourier
open PhasePowersReplay FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay Vertices205 FastTree205
set_option maxHeartbeats 2000000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem all_reduced (P : Int→R×R) (O : P 0=(1,0))
    (A : ∀ i j,P (i+j)=cmul (P i) (P j))
    (U : normSq (P 1).1 (P 1).2=1) (Z : (P 205).2=0)
    (H : ∀ i : Int,0<i→i<205→0<(P i).2)
    (a b c : Nat) (La : 0<a) (ab : a<b) (bc : b<c) (cn : c<205)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 205 a b) :
    special a b c=true∨CutOrSingle 205 (fun i=>asPoint (P (2*(i:Int)))) a b c := by
  have V := supports P O A U Z H
  unfold firstLabel at lc
  unfold pastLabel at uc
  have HA : a≤101 := by omega
  by_cases HB50 : a≤50
  · by_cases HB25 : a≤25
    · by_cases HB12 : a≤12
      · by_cases HB6 : a≤6
        · by_cases HB3 : a≤3
          · by_cases HB1 : a≤1
            · exact FastProof205_1.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB2 : a≤2
              · exact FastProof205_2.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof205_3.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB4 : a≤4
            · exact FastProof205_4.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB5 : a≤5
              · exact FastProof205_5.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof205_6.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB9 : a≤9
          · by_cases HB7 : a≤7
            · exact FastProof205_7.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB8 : a≤8
              · exact FastProof205_8.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof205_9.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB10 : a≤10
            · exact FastProof205_10.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB11 : a≤11
              · exact FastProof205_11.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof205_12.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB18 : a≤18
        · by_cases HB15 : a≤15
          · by_cases HB13 : a≤13
            · exact FastProof205_13.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB14 : a≤14
              · exact FastProof205_14.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof205_15.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB16 : a≤16
            · exact FastProof205_16.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB17 : a≤17
              · exact FastProof205_17.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof205_18.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB21 : a≤21
          · by_cases HB19 : a≤19
            · exact FastProof205_19.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB20 : a≤20
              · exact FastProof205_20.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof205_21.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB23 : a≤23
            · by_cases HB22 : a≤22
              · exact FastProof205_22.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof205_23.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB24 : a≤24
              · exact FastProof205_24.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof205_25.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
    · by_cases HB37 : a≤37
      · by_cases HB31 : a≤31
        · by_cases HB28 : a≤28
          · by_cases HB26 : a≤26
            · exact FastProof205_26.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB27 : a≤27
              · exact FastProof205_27.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof205_28.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB29 : a≤29
            · exact FastProof205_29.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB30 : a≤30
              · exact FastProof205_30.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof205_31.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB34 : a≤34
          · by_cases HB32 : a≤32
            · exact FastProof205_32.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB33 : a≤33
              · exact FastProof205_33.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof205_34.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB35 : a≤35
            · exact FastProof205_35.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB36 : a≤36
              · exact FastProof205_36.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof205_37.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB43 : a≤43
        · by_cases HB40 : a≤40
          · by_cases HB38 : a≤38
            · exact FastProof205_38.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB39 : a≤39
              · exact FastProof205_39.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof205_40.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB41 : a≤41
            · exact FastProof205_41.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB42 : a≤42
              · exact FastProof205_42.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof205_43.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB46 : a≤46
          · by_cases HB44 : a≤44
            · exact FastProof205_44.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB45 : a≤45
              · exact FastProof205_45.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof205_46.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB48 : a≤48
            · by_cases HB47 : a≤47
              · exact FastProof205_47.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof205_48.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB49 : a≤49
              · exact FastProof205_49.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof205_50.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
  · by_cases HB75 : a≤75
    · by_cases HB62 : a≤62
      · by_cases HB56 : a≤56
        · by_cases HB53 : a≤53
          · by_cases HB51 : a≤51
            · exact FastProof205_51.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB52 : a≤52
              · exact FastProof205_52.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof205_53.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB54 : a≤54
            · exact FastProof205_54.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB55 : a≤55
              · exact FastProof205_55.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof205_56.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB59 : a≤59
          · by_cases HB57 : a≤57
            · exact FastProof205_57.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB58 : a≤58
              · exact FastProof205_58.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof205_59.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB60 : a≤60
            · exact FastProof205_60.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB61 : a≤61
              · exact FastProof205_61.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof205_62.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB68 : a≤68
        · by_cases HB65 : a≤65
          · by_cases HB63 : a≤63
            · exact FastProof205_63.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB64 : a≤64
              · exact FastProof205_64.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof205_65.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB66 : a≤66
            · exact FastProof205_66.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB67 : a≤67
              · exact FastProof205_67.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof205_68.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB71 : a≤71
          · by_cases HB69 : a≤69
            · exact FastProof205_69.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB70 : a≤70
              · exact FastProof205_70.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof205_71.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB73 : a≤73
            · by_cases HB72 : a≤72
              · exact FastProof205_72.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof205_73.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB74 : a≤74
              · exact FastProof205_74.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof205_75.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
    · by_cases HB88 : a≤88
      · by_cases HB81 : a≤81
        · by_cases HB78 : a≤78
          · by_cases HB76 : a≤76
            · exact FastProof205_76.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB77 : a≤77
              · exact FastProof205_77.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof205_78.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB79 : a≤79
            · exact FastProof205_79.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB80 : a≤80
              · exact FastProof205_80.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof205_81.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB84 : a≤84
          · by_cases HB82 : a≤82
            · exact FastProof205_82.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB83 : a≤83
              · exact FastProof205_83.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof205_84.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB86 : a≤86
            · by_cases HB85 : a≤85
              · exact FastProof205_85.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof205_86.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB87 : a≤87
              · exact FastProof205_87.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof205_88.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB94 : a≤94
        · by_cases HB91 : a≤91
          · by_cases HB89 : a≤89
            · exact FastProof205_89.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB90 : a≤90
              · exact FastProof205_90.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof205_91.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB92 : a≤92
            · exact FastProof205_92.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB93 : a≤93
              · exact FastProof205_93.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof205_94.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB97 : a≤97
          · by_cases HB95 : a≤95
            · exact FastProof205_95.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB96 : a≤96
              · exact FastProof205_96.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof205_97.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB99 : a≤99
            · by_cases HB98 : a≤98
              · exact FastProof205_98.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof205_99.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB100 : a≤100
              · exact FastProof205_100.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof205_101.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
end A359009.FastOrder205
