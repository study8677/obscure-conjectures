import FastProof213_1
import FastProof213_2
import FastProof213_3
import FastProof213_4
import FastProof213_5
import FastProof213_6
import FastProof213_7
import FastProof213_8
import FastProof213_9
import FastProof213_10
import FastProof213_11
import FastProof213_12
import FastProof213_13
import FastProof213_14
import FastProof213_15
import FastProof213_16
import FastProof213_17
import FastProof213_18
import FastProof213_19
import FastProof213_20
import FastProof213_21
import FastProof213_22
import FastProof213_23
import FastProof213_24
import FastProof213_25
import FastProof213_26
import FastProof213_27
import FastProof213_28
import FastProof213_29
import FastProof213_30
import FastProof213_31
import FastProof213_32
import FastProof213_33
import FastProof213_34
import FastProof213_35
import FastProof213_36
import FastProof213_37
import FastProof213_38
import FastProof213_39
import FastProof213_40
import FastProof213_41
import FastProof213_42
import FastProof213_43
import FastProof213_44
import FastProof213_45
import FastProof213_46
import FastProof213_47
import FastProof213_48
import FastProof213_49
import FastProof213_50
import FastProof213_51
import FastProof213_52
import FastProof213_53
import FastProof213_54
import FastProof213_55
import FastProof213_56
import FastProof213_57
import FastProof213_58
import FastProof213_59
import FastProof213_60
import FastProof213_61
import FastProof213_62
import FastProof213_63
import FastProof213_64
import FastProof213_65
import FastProof213_66
import FastProof213_67
import FastProof213_68
import FastProof213_69
import FastProof213_70
import FastProof213_71
import FastProof213_72
import FastProof213_73
import FastProof213_74
import FastProof213_75
import FastProof213_76
import FastProof213_77
import FastProof213_78
import FastProof213_79
import FastProof213_80
import FastProof213_81
import FastProof213_82
import FastProof213_83
import FastProof213_84
import FastProof213_85
import FastProof213_86
import FastProof213_87
import FastProof213_88
import FastProof213_89
import FastProof213_90
import FastProof213_91
import FastProof213_92
import FastProof213_93
import FastProof213_94
import FastProof213_95
import FastProof213_96
import FastProof213_97
import FastProof213_98
import FastProof213_99
import FastProof213_100
import FastProof213_101
import FastProof213_102
import FastProof213_103
import FastProof213_104
import FastProof213_105

namespace A359009.FastOrder213
open Lean.Grind Std A401089 ComplexPair OrderedRing OrderedCircle SupportFourier
open PhasePowersReplay FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay Vertices213 FastTree213
set_option maxHeartbeats 2000000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem all_reduced (P : Int→R×R) (O : P 0=(1,0))
    (A : ∀ i j,P (i+j)=cmul (P i) (P j))
    (U : normSq (P 1).1 (P 1).2=1) (Z : (P 213).2=0)
    (H : ∀ i : Int,0<i→i<213→0<(P i).2)
    (a b c : Nat) (La : 0<a) (ab : a<b) (bc : b<c) (cn : c<213)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 213 a b) :
    special a b c=true∨CutOrSingle 213 (fun i=>asPoint (P (2*(i:Int)))) a b c := by
  have V := supports P O A U Z H
  unfold firstLabel at lc
  unfold pastLabel at uc
  have HA : a≤105 := by omega
  by_cases HB52 : a≤52
  · by_cases HB26 : a≤26
    · by_cases HB13 : a≤13
      · by_cases HB6 : a≤6
        · by_cases HB3 : a≤3
          · by_cases HB1 : a≤1
            · exact FastProof213_1.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB2 : a≤2
              · exact FastProof213_2.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof213_3.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB4 : a≤4
            · exact FastProof213_4.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB5 : a≤5
              · exact FastProof213_5.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof213_6.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB9 : a≤9
          · by_cases HB7 : a≤7
            · exact FastProof213_7.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB8 : a≤8
              · exact FastProof213_8.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof213_9.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB11 : a≤11
            · by_cases HB10 : a≤10
              · exact FastProof213_10.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof213_11.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB12 : a≤12
              · exact FastProof213_12.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof213_13.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB19 : a≤19
        · by_cases HB16 : a≤16
          · by_cases HB14 : a≤14
            · exact FastProof213_14.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB15 : a≤15
              · exact FastProof213_15.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof213_16.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB17 : a≤17
            · exact FastProof213_17.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB18 : a≤18
              · exact FastProof213_18.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof213_19.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB22 : a≤22
          · by_cases HB20 : a≤20
            · exact FastProof213_20.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB21 : a≤21
              · exact FastProof213_21.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof213_22.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB24 : a≤24
            · by_cases HB23 : a≤23
              · exact FastProof213_23.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof213_24.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB25 : a≤25
              · exact FastProof213_25.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof213_26.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
    · by_cases HB39 : a≤39
      · by_cases HB32 : a≤32
        · by_cases HB29 : a≤29
          · by_cases HB27 : a≤27
            · exact FastProof213_27.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB28 : a≤28
              · exact FastProof213_28.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof213_29.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB30 : a≤30
            · exact FastProof213_30.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB31 : a≤31
              · exact FastProof213_31.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof213_32.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB35 : a≤35
          · by_cases HB33 : a≤33
            · exact FastProof213_33.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB34 : a≤34
              · exact FastProof213_34.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof213_35.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB37 : a≤37
            · by_cases HB36 : a≤36
              · exact FastProof213_36.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof213_37.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB38 : a≤38
              · exact FastProof213_38.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof213_39.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB45 : a≤45
        · by_cases HB42 : a≤42
          · by_cases HB40 : a≤40
            · exact FastProof213_40.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB41 : a≤41
              · exact FastProof213_41.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof213_42.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB43 : a≤43
            · exact FastProof213_43.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB44 : a≤44
              · exact FastProof213_44.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof213_45.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB48 : a≤48
          · by_cases HB46 : a≤46
            · exact FastProof213_46.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB47 : a≤47
              · exact FastProof213_47.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof213_48.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB50 : a≤50
            · by_cases HB49 : a≤49
              · exact FastProof213_49.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof213_50.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB51 : a≤51
              · exact FastProof213_51.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof213_52.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
  · by_cases HB78 : a≤78
    · by_cases HB65 : a≤65
      · by_cases HB58 : a≤58
        · by_cases HB55 : a≤55
          · by_cases HB53 : a≤53
            · exact FastProof213_53.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB54 : a≤54
              · exact FastProof213_54.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof213_55.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB56 : a≤56
            · exact FastProof213_56.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB57 : a≤57
              · exact FastProof213_57.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof213_58.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB61 : a≤61
          · by_cases HB59 : a≤59
            · exact FastProof213_59.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB60 : a≤60
              · exact FastProof213_60.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof213_61.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB63 : a≤63
            · by_cases HB62 : a≤62
              · exact FastProof213_62.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof213_63.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB64 : a≤64
              · exact FastProof213_64.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof213_65.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB71 : a≤71
        · by_cases HB68 : a≤68
          · by_cases HB66 : a≤66
            · exact FastProof213_66.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB67 : a≤67
              · exact FastProof213_67.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof213_68.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB69 : a≤69
            · exact FastProof213_69.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB70 : a≤70
              · exact FastProof213_70.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof213_71.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB74 : a≤74
          · by_cases HB72 : a≤72
            · exact FastProof213_72.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB73 : a≤73
              · exact FastProof213_73.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof213_74.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB76 : a≤76
            · by_cases HB75 : a≤75
              · exact FastProof213_75.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof213_76.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB77 : a≤77
              · exact FastProof213_77.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof213_78.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
    · by_cases HB91 : a≤91
      · by_cases HB84 : a≤84
        · by_cases HB81 : a≤81
          · by_cases HB79 : a≤79
            · exact FastProof213_79.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB80 : a≤80
              · exact FastProof213_80.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof213_81.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB82 : a≤82
            · exact FastProof213_82.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB83 : a≤83
              · exact FastProof213_83.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof213_84.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB87 : a≤87
          · by_cases HB85 : a≤85
            · exact FastProof213_85.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB86 : a≤86
              · exact FastProof213_86.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof213_87.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB89 : a≤89
            · by_cases HB88 : a≤88
              · exact FastProof213_88.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof213_89.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB90 : a≤90
              · exact FastProof213_90.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof213_91.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB98 : a≤98
        · by_cases HB94 : a≤94
          · by_cases HB92 : a≤92
            · exact FastProof213_92.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB93 : a≤93
              · exact FastProof213_93.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof213_94.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB96 : a≤96
            · by_cases HB95 : a≤95
              · exact FastProof213_95.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof213_96.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB97 : a≤97
              · exact FastProof213_97.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof213_98.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB101 : a≤101
          · by_cases HB99 : a≤99
            · exact FastProof213_99.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB100 : a≤100
              · exact FastProof213_100.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof213_101.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB103 : a≤103
            · by_cases HB102 : a≤102
              · exact FastProof213_102.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof213_103.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB104 : a≤104
              · exact FastProof213_104.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof213_105.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
end A359009.FastOrder213
