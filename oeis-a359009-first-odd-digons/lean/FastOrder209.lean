import FastProof209_1
import FastProof209_2
import FastProof209_3
import FastProof209_4
import FastProof209_5
import FastProof209_6
import FastProof209_7
import FastProof209_8
import FastProof209_9
import FastProof209_10
import FastProof209_11
import FastProof209_12
import FastProof209_13
import FastProof209_14
import FastProof209_15
import FastProof209_16
import FastProof209_17
import FastProof209_18
import FastProof209_19
import FastProof209_20
import FastProof209_21
import FastProof209_22
import FastProof209_23
import FastProof209_24
import FastProof209_25
import FastProof209_26
import FastProof209_27
import FastProof209_28
import FastProof209_29
import FastProof209_30
import FastProof209_31
import FastProof209_32
import FastProof209_33
import FastProof209_34
import FastProof209_35
import FastProof209_36
import FastProof209_37
import FastProof209_38
import FastProof209_39
import FastProof209_40
import FastProof209_41
import FastProof209_42
import FastProof209_43
import FastProof209_44
import FastProof209_45
import FastProof209_46
import FastProof209_47
import FastProof209_48
import FastProof209_49
import FastProof209_50
import FastProof209_51
import FastProof209_52
import FastProof209_53
import FastProof209_54
import FastProof209_55
import FastProof209_56
import FastProof209_57
import FastProof209_58
import FastProof209_59
import FastProof209_60
import FastProof209_61
import FastProof209_62
import FastProof209_63
import FastProof209_64
import FastProof209_65
import FastProof209_66
import FastProof209_67
import FastProof209_68
import FastProof209_69
import FastProof209_70
import FastProof209_71
import FastProof209_72
import FastProof209_73
import FastProof209_74
import FastProof209_75
import FastProof209_76
import FastProof209_77
import FastProof209_78
import FastProof209_79
import FastProof209_80
import FastProof209_81
import FastProof209_82
import FastProof209_83
import FastProof209_84
import FastProof209_85
import FastProof209_86
import FastProof209_87
import FastProof209_88
import FastProof209_89
import FastProof209_90
import FastProof209_91
import FastProof209_92
import FastProof209_93
import FastProof209_94
import FastProof209_95
import FastProof209_96
import FastProof209_97
import FastProof209_98
import FastProof209_99
import FastProof209_100
import FastProof209_101
import FastProof209_102
import FastProof209_103

namespace A359009.FastOrder209
open Lean.Grind Std A401089 ComplexPair OrderedRing OrderedCircle SupportFourier
open PhasePowersReplay FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay Vertices209 FastTree209
set_option maxHeartbeats 2000000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem all_reduced (P : Int→R×R) (O : P 0=(1,0))
    (A : ∀ i j,P (i+j)=cmul (P i) (P j))
    (U : normSq (P 1).1 (P 1).2=1) (Z : (P 209).2=0)
    (H : ∀ i : Int,0<i→i<209→0<(P i).2)
    (a b c : Nat) (La : 0<a) (ab : a<b) (bc : b<c) (cn : c<209)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 209 a b) :
    special a b c=true∨CutOrSingle 209 (fun i=>asPoint (P (2*(i:Int)))) a b c := by
  have V := supports P O A U Z H
  unfold firstLabel at lc
  unfold pastLabel at uc
  have HA : a≤103 := by omega
  by_cases HB51 : a≤51
  · by_cases HB25 : a≤25
    · by_cases HB12 : a≤12
      · by_cases HB6 : a≤6
        · by_cases HB3 : a≤3
          · by_cases HB1 : a≤1
            · exact FastProof209_1.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB2 : a≤2
              · exact FastProof209_2.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof209_3.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB4 : a≤4
            · exact FastProof209_4.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB5 : a≤5
              · exact FastProof209_5.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof209_6.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB9 : a≤9
          · by_cases HB7 : a≤7
            · exact FastProof209_7.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB8 : a≤8
              · exact FastProof209_8.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof209_9.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB10 : a≤10
            · exact FastProof209_10.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB11 : a≤11
              · exact FastProof209_11.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof209_12.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB18 : a≤18
        · by_cases HB15 : a≤15
          · by_cases HB13 : a≤13
            · exact FastProof209_13.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB14 : a≤14
              · exact FastProof209_14.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof209_15.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB16 : a≤16
            · exact FastProof209_16.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB17 : a≤17
              · exact FastProof209_17.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof209_18.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB21 : a≤21
          · by_cases HB19 : a≤19
            · exact FastProof209_19.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB20 : a≤20
              · exact FastProof209_20.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof209_21.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB23 : a≤23
            · by_cases HB22 : a≤22
              · exact FastProof209_22.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof209_23.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB24 : a≤24
              · exact FastProof209_24.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof209_25.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
    · by_cases HB38 : a≤38
      · by_cases HB31 : a≤31
        · by_cases HB28 : a≤28
          · by_cases HB26 : a≤26
            · exact FastProof209_26.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB27 : a≤27
              · exact FastProof209_27.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof209_28.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB29 : a≤29
            · exact FastProof209_29.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB30 : a≤30
              · exact FastProof209_30.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof209_31.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB34 : a≤34
          · by_cases HB32 : a≤32
            · exact FastProof209_32.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB33 : a≤33
              · exact FastProof209_33.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof209_34.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB36 : a≤36
            · by_cases HB35 : a≤35
              · exact FastProof209_35.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof209_36.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB37 : a≤37
              · exact FastProof209_37.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof209_38.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB44 : a≤44
        · by_cases HB41 : a≤41
          · by_cases HB39 : a≤39
            · exact FastProof209_39.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB40 : a≤40
              · exact FastProof209_40.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof209_41.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB42 : a≤42
            · exact FastProof209_42.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB43 : a≤43
              · exact FastProof209_43.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof209_44.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB47 : a≤47
          · by_cases HB45 : a≤45
            · exact FastProof209_45.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB46 : a≤46
              · exact FastProof209_46.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof209_47.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB49 : a≤49
            · by_cases HB48 : a≤48
              · exact FastProof209_48.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof209_49.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB50 : a≤50
              · exact FastProof209_50.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof209_51.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
  · by_cases HB77 : a≤77
    · by_cases HB64 : a≤64
      · by_cases HB57 : a≤57
        · by_cases HB54 : a≤54
          · by_cases HB52 : a≤52
            · exact FastProof209_52.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB53 : a≤53
              · exact FastProof209_53.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof209_54.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB55 : a≤55
            · exact FastProof209_55.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB56 : a≤56
              · exact FastProof209_56.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof209_57.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB60 : a≤60
          · by_cases HB58 : a≤58
            · exact FastProof209_58.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB59 : a≤59
              · exact FastProof209_59.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof209_60.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB62 : a≤62
            · by_cases HB61 : a≤61
              · exact FastProof209_61.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof209_62.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB63 : a≤63
              · exact FastProof209_63.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof209_64.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB70 : a≤70
        · by_cases HB67 : a≤67
          · by_cases HB65 : a≤65
            · exact FastProof209_65.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB66 : a≤66
              · exact FastProof209_66.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof209_67.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB68 : a≤68
            · exact FastProof209_68.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB69 : a≤69
              · exact FastProof209_69.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof209_70.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB73 : a≤73
          · by_cases HB71 : a≤71
            · exact FastProof209_71.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB72 : a≤72
              · exact FastProof209_72.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof209_73.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB75 : a≤75
            · by_cases HB74 : a≤74
              · exact FastProof209_74.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof209_75.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB76 : a≤76
              · exact FastProof209_76.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof209_77.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
    · by_cases HB90 : a≤90
      · by_cases HB83 : a≤83
        · by_cases HB80 : a≤80
          · by_cases HB78 : a≤78
            · exact FastProof209_78.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB79 : a≤79
              · exact FastProof209_79.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof209_80.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB81 : a≤81
            · exact FastProof209_81.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB82 : a≤82
              · exact FastProof209_82.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof209_83.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB86 : a≤86
          · by_cases HB84 : a≤84
            · exact FastProof209_84.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB85 : a≤85
              · exact FastProof209_85.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof209_86.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB88 : a≤88
            · by_cases HB87 : a≤87
              · exact FastProof209_87.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof209_88.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB89 : a≤89
              · exact FastProof209_89.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof209_90.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB96 : a≤96
        · by_cases HB93 : a≤93
          · by_cases HB91 : a≤91
            · exact FastProof209_91.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB92 : a≤92
              · exact FastProof209_92.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof209_93.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB94 : a≤94
            · exact FastProof209_94.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB95 : a≤95
              · exact FastProof209_95.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof209_96.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB99 : a≤99
          · by_cases HB97 : a≤97
            · exact FastProof209_97.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB98 : a≤98
              · exact FastProof209_98.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof209_99.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB101 : a≤101
            · by_cases HB100 : a≤100
              · exact FastProof209_100.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof209_101.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB102 : a≤102
              · exact FastProof209_102.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof209_103.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
end A359009.FastOrder209
