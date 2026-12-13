import FastProof207_1
import FastProof207_2
import FastProof207_3
import FastProof207_4
import FastProof207_5
import FastProof207_6
import FastProof207_7
import FastProof207_8
import FastProof207_9
import FastProof207_10
import FastProof207_11
import FastProof207_12
import FastProof207_13
import FastProof207_14
import FastProof207_15
import FastProof207_16
import FastProof207_17
import FastProof207_18
import FastProof207_19
import FastProof207_20
import FastProof207_21
import FastProof207_22
import FastProof207_23
import FastProof207_24
import FastProof207_25
import FastProof207_26
import FastProof207_27
import FastProof207_28
import FastProof207_29
import FastProof207_30
import FastProof207_31
import FastProof207_32
import FastProof207_33
import FastProof207_34
import FastProof207_35
import FastProof207_36
import FastProof207_37
import FastProof207_38
import FastProof207_39
import FastProof207_40
import FastProof207_41
import FastProof207_42
import FastProof207_43
import FastProof207_44
import FastProof207_45
import FastProof207_46
import FastProof207_47
import FastProof207_48
import FastProof207_49
import FastProof207_50
import FastProof207_51
import FastProof207_52
import FastProof207_53
import FastProof207_54
import FastProof207_55
import FastProof207_56
import FastProof207_57
import FastProof207_58
import FastProof207_59
import FastProof207_60
import FastProof207_61
import FastProof207_62
import FastProof207_63
import FastProof207_64
import FastProof207_65
import FastProof207_66
import FastProof207_67
import FastProof207_68
import FastProof207_69
import FastProof207_70
import FastProof207_71
import FastProof207_72
import FastProof207_73
import FastProof207_74
import FastProof207_75
import FastProof207_76
import FastProof207_77
import FastProof207_78
import FastProof207_79
import FastProof207_80
import FastProof207_81
import FastProof207_82
import FastProof207_83
import FastProof207_84
import FastProof207_85
import FastProof207_86
import FastProof207_87
import FastProof207_88
import FastProof207_89
import FastProof207_90
import FastProof207_91
import FastProof207_92
import FastProof207_93
import FastProof207_94
import FastProof207_95
import FastProof207_96
import FastProof207_97
import FastProof207_98
import FastProof207_99
import FastProof207_100
import FastProof207_101
import FastProof207_102

namespace A359009.FastOrder207
open Lean.Grind Std A401089 ComplexPair OrderedRing OrderedCircle SupportFourier
open PhasePowersReplay FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay Vertices207 FastTree207
set_option maxHeartbeats 2000000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem all_reduced (P : Int→R×R) (O : P 0=(1,0))
    (A : ∀ i j,P (i+j)=cmul (P i) (P j))
    (U : normSq (P 1).1 (P 1).2=1) (Z : (P 207).2=0)
    (H : ∀ i : Int,0<i→i<207→0<(P i).2)
    (a b c : Nat) (La : 0<a) (ab : a<b) (bc : b<c) (cn : c<207)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 207 a b) :
    special a b c=true∨CutOrSingle 207 (fun i=>asPoint (P (2*(i:Int)))) a b c := by
  have V := supports P O A U Z H
  unfold firstLabel at lc
  unfold pastLabel at uc
  have HA : a≤102 := by omega
  by_cases HB51 : a≤51
  · by_cases HB25 : a≤25
    · by_cases HB12 : a≤12
      · by_cases HB6 : a≤6
        · by_cases HB3 : a≤3
          · by_cases HB1 : a≤1
            · exact FastProof207_1.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB2 : a≤2
              · exact FastProof207_2.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof207_3.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB4 : a≤4
            · exact FastProof207_4.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB5 : a≤5
              · exact FastProof207_5.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof207_6.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB9 : a≤9
          · by_cases HB7 : a≤7
            · exact FastProof207_7.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB8 : a≤8
              · exact FastProof207_8.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof207_9.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB10 : a≤10
            · exact FastProof207_10.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB11 : a≤11
              · exact FastProof207_11.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof207_12.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB18 : a≤18
        · by_cases HB15 : a≤15
          · by_cases HB13 : a≤13
            · exact FastProof207_13.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB14 : a≤14
              · exact FastProof207_14.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof207_15.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB16 : a≤16
            · exact FastProof207_16.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB17 : a≤17
              · exact FastProof207_17.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof207_18.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB21 : a≤21
          · by_cases HB19 : a≤19
            · exact FastProof207_19.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB20 : a≤20
              · exact FastProof207_20.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof207_21.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB23 : a≤23
            · by_cases HB22 : a≤22
              · exact FastProof207_22.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof207_23.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB24 : a≤24
              · exact FastProof207_24.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof207_25.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
    · by_cases HB38 : a≤38
      · by_cases HB31 : a≤31
        · by_cases HB28 : a≤28
          · by_cases HB26 : a≤26
            · exact FastProof207_26.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB27 : a≤27
              · exact FastProof207_27.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof207_28.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB29 : a≤29
            · exact FastProof207_29.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB30 : a≤30
              · exact FastProof207_30.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof207_31.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB34 : a≤34
          · by_cases HB32 : a≤32
            · exact FastProof207_32.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB33 : a≤33
              · exact FastProof207_33.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof207_34.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB36 : a≤36
            · by_cases HB35 : a≤35
              · exact FastProof207_35.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof207_36.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB37 : a≤37
              · exact FastProof207_37.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof207_38.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB44 : a≤44
        · by_cases HB41 : a≤41
          · by_cases HB39 : a≤39
            · exact FastProof207_39.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB40 : a≤40
              · exact FastProof207_40.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof207_41.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB42 : a≤42
            · exact FastProof207_42.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB43 : a≤43
              · exact FastProof207_43.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof207_44.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB47 : a≤47
          · by_cases HB45 : a≤45
            · exact FastProof207_45.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB46 : a≤46
              · exact FastProof207_46.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof207_47.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB49 : a≤49
            · by_cases HB48 : a≤48
              · exact FastProof207_48.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof207_49.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB50 : a≤50
              · exact FastProof207_50.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof207_51.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
  · by_cases HB76 : a≤76
    · by_cases HB63 : a≤63
      · by_cases HB57 : a≤57
        · by_cases HB54 : a≤54
          · by_cases HB52 : a≤52
            · exact FastProof207_52.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB53 : a≤53
              · exact FastProof207_53.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof207_54.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB55 : a≤55
            · exact FastProof207_55.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB56 : a≤56
              · exact FastProof207_56.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof207_57.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB60 : a≤60
          · by_cases HB58 : a≤58
            · exact FastProof207_58.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB59 : a≤59
              · exact FastProof207_59.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof207_60.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB61 : a≤61
            · exact FastProof207_61.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB62 : a≤62
              · exact FastProof207_62.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof207_63.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB69 : a≤69
        · by_cases HB66 : a≤66
          · by_cases HB64 : a≤64
            · exact FastProof207_64.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB65 : a≤65
              · exact FastProof207_65.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof207_66.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB67 : a≤67
            · exact FastProof207_67.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB68 : a≤68
              · exact FastProof207_68.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof207_69.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB72 : a≤72
          · by_cases HB70 : a≤70
            · exact FastProof207_70.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB71 : a≤71
              · exact FastProof207_71.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof207_72.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB74 : a≤74
            · by_cases HB73 : a≤73
              · exact FastProof207_73.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof207_74.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB75 : a≤75
              · exact FastProof207_75.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof207_76.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
    · by_cases HB89 : a≤89
      · by_cases HB82 : a≤82
        · by_cases HB79 : a≤79
          · by_cases HB77 : a≤77
            · exact FastProof207_77.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB78 : a≤78
              · exact FastProof207_78.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof207_79.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB80 : a≤80
            · exact FastProof207_80.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB81 : a≤81
              · exact FastProof207_81.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof207_82.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB85 : a≤85
          · by_cases HB83 : a≤83
            · exact FastProof207_83.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB84 : a≤84
              · exact FastProof207_84.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof207_85.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB87 : a≤87
            · by_cases HB86 : a≤86
              · exact FastProof207_86.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof207_87.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB88 : a≤88
              · exact FastProof207_88.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof207_89.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB95 : a≤95
        · by_cases HB92 : a≤92
          · by_cases HB90 : a≤90
            · exact FastProof207_90.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB91 : a≤91
              · exact FastProof207_91.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof207_92.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB93 : a≤93
            · exact FastProof207_93.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB94 : a≤94
              · exact FastProof207_94.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof207_95.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB98 : a≤98
          · by_cases HB96 : a≤96
            · exact FastProof207_96.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB97 : a≤97
              · exact FastProof207_97.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof207_98.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB100 : a≤100
            · by_cases HB99 : a≤99
              · exact FastProof207_99.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof207_100.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB101 : a≤101
              · exact FastProof207_101.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof207_102.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
end A359009.FastOrder207
