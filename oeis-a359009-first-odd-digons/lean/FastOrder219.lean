import FastProof219_1
import FastProof219_2
import FastProof219_3
import FastProof219_4
import FastProof219_5
import FastProof219_6
import FastProof219_7
import FastProof219_8
import FastProof219_9
import FastProof219_10
import FastProof219_11
import FastProof219_12
import FastProof219_13
import FastProof219_14
import FastProof219_15
import FastProof219_16
import FastProof219_17
import FastProof219_18
import FastProof219_19
import FastProof219_20
import FastProof219_21
import FastProof219_22
import FastProof219_23
import FastProof219_24
import FastProof219_25
import FastProof219_26
import FastProof219_27
import FastProof219_28
import FastProof219_29
import FastProof219_30
import FastProof219_31
import FastProof219_32
import FastProof219_33
import FastProof219_34
import FastProof219_35
import FastProof219_36
import FastProof219_37
import FastProof219_38
import FastProof219_39
import FastProof219_40
import FastProof219_41
import FastProof219_42
import FastProof219_43
import FastProof219_44
import FastProof219_45
import FastProof219_46
import FastProof219_47
import FastProof219_48
import FastProof219_49
import FastProof219_50
import FastProof219_51
import FastProof219_52
import FastProof219_53
import FastProof219_54
import FastProof219_55
import FastProof219_56
import FastProof219_57
import FastProof219_58
import FastProof219_59
import FastProof219_60
import FastProof219_61
import FastProof219_62
import FastProof219_63
import FastProof219_64
import FastProof219_65
import FastProof219_66
import FastProof219_67
import FastProof219_68
import FastProof219_69
import FastProof219_70
import FastProof219_71
import FastProof219_72
import FastProof219_73
import FastProof219_74
import FastProof219_75
import FastProof219_76
import FastProof219_77
import FastProof219_78
import FastProof219_79
import FastProof219_80
import FastProof219_81
import FastProof219_82
import FastProof219_83
import FastProof219_84
import FastProof219_85
import FastProof219_86
import FastProof219_87
import FastProof219_88
import FastProof219_89
import FastProof219_90
import FastProof219_91
import FastProof219_92
import FastProof219_93
import FastProof219_94
import FastProof219_95
import FastProof219_96
import FastProof219_97
import FastProof219_98
import FastProof219_99
import FastProof219_100
import FastProof219_101
import FastProof219_102
import FastProof219_103
import FastProof219_104
import FastProof219_105
import FastProof219_106
import FastProof219_107
import FastProof219_108

namespace A359009.FastOrder219
open Lean.Grind Std A401089 ComplexPair OrderedRing OrderedCircle SupportFourier
open PhasePowersReplay FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay Vertices219 FastTree219
set_option maxHeartbeats 2000000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem all_reduced (P : Int→R×R) (O : P 0=(1,0))
    (A : ∀ i j,P (i+j)=cmul (P i) (P j))
    (U : normSq (P 1).1 (P 1).2=1) (Z : (P 219).2=0)
    (H : ∀ i : Int,0<i→i<219→0<(P i).2)
    (a b c : Nat) (La : 0<a) (ab : a<b) (bc : b<c) (cn : c<219)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 219 a b) :
    special a b c=true∨CutOrSingle 219 (fun i=>asPoint (P (2*(i:Int)))) a b c := by
  have V := supports P O A U Z H
  unfold firstLabel at lc
  unfold pastLabel at uc
  have HA : a≤108 := by omega
  by_cases HB54 : a≤54
  · by_cases HB27 : a≤27
    · by_cases HB13 : a≤13
      · by_cases HB6 : a≤6
        · by_cases HB3 : a≤3
          · by_cases HB1 : a≤1
            · exact FastProof219_1.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB2 : a≤2
              · exact FastProof219_2.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof219_3.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB4 : a≤4
            · exact FastProof219_4.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB5 : a≤5
              · exact FastProof219_5.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof219_6.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB9 : a≤9
          · by_cases HB7 : a≤7
            · exact FastProof219_7.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB8 : a≤8
              · exact FastProof219_8.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof219_9.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB11 : a≤11
            · by_cases HB10 : a≤10
              · exact FastProof219_10.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof219_11.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB12 : a≤12
              · exact FastProof219_12.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof219_13.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB20 : a≤20
        · by_cases HB16 : a≤16
          · by_cases HB14 : a≤14
            · exact FastProof219_14.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB15 : a≤15
              · exact FastProof219_15.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof219_16.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB18 : a≤18
            · by_cases HB17 : a≤17
              · exact FastProof219_17.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof219_18.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB19 : a≤19
              · exact FastProof219_19.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof219_20.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB23 : a≤23
          · by_cases HB21 : a≤21
            · exact FastProof219_21.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB22 : a≤22
              · exact FastProof219_22.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof219_23.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB25 : a≤25
            · by_cases HB24 : a≤24
              · exact FastProof219_24.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof219_25.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB26 : a≤26
              · exact FastProof219_26.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof219_27.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
    · by_cases HB40 : a≤40
      · by_cases HB33 : a≤33
        · by_cases HB30 : a≤30
          · by_cases HB28 : a≤28
            · exact FastProof219_28.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB29 : a≤29
              · exact FastProof219_29.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof219_30.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB31 : a≤31
            · exact FastProof219_31.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB32 : a≤32
              · exact FastProof219_32.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof219_33.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB36 : a≤36
          · by_cases HB34 : a≤34
            · exact FastProof219_34.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB35 : a≤35
              · exact FastProof219_35.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof219_36.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB38 : a≤38
            · by_cases HB37 : a≤37
              · exact FastProof219_37.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof219_38.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB39 : a≤39
              · exact FastProof219_39.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof219_40.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB47 : a≤47
        · by_cases HB43 : a≤43
          · by_cases HB41 : a≤41
            · exact FastProof219_41.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB42 : a≤42
              · exact FastProof219_42.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof219_43.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB45 : a≤45
            · by_cases HB44 : a≤44
              · exact FastProof219_44.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof219_45.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB46 : a≤46
              · exact FastProof219_46.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof219_47.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB50 : a≤50
          · by_cases HB48 : a≤48
            · exact FastProof219_48.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB49 : a≤49
              · exact FastProof219_49.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof219_50.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB52 : a≤52
            · by_cases HB51 : a≤51
              · exact FastProof219_51.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof219_52.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB53 : a≤53
              · exact FastProof219_53.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof219_54.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
  · by_cases HB81 : a≤81
    · by_cases HB67 : a≤67
      · by_cases HB60 : a≤60
        · by_cases HB57 : a≤57
          · by_cases HB55 : a≤55
            · exact FastProof219_55.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB56 : a≤56
              · exact FastProof219_56.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof219_57.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB58 : a≤58
            · exact FastProof219_58.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB59 : a≤59
              · exact FastProof219_59.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof219_60.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB63 : a≤63
          · by_cases HB61 : a≤61
            · exact FastProof219_61.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB62 : a≤62
              · exact FastProof219_62.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof219_63.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB65 : a≤65
            · by_cases HB64 : a≤64
              · exact FastProof219_64.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof219_65.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB66 : a≤66
              · exact FastProof219_66.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof219_67.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB74 : a≤74
        · by_cases HB70 : a≤70
          · by_cases HB68 : a≤68
            · exact FastProof219_68.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB69 : a≤69
              · exact FastProof219_69.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof219_70.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB72 : a≤72
            · by_cases HB71 : a≤71
              · exact FastProof219_71.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof219_72.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB73 : a≤73
              · exact FastProof219_73.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof219_74.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB77 : a≤77
          · by_cases HB75 : a≤75
            · exact FastProof219_75.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB76 : a≤76
              · exact FastProof219_76.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof219_77.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB79 : a≤79
            · by_cases HB78 : a≤78
              · exact FastProof219_78.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof219_79.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB80 : a≤80
              · exact FastProof219_80.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof219_81.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
    · by_cases HB94 : a≤94
      · by_cases HB87 : a≤87
        · by_cases HB84 : a≤84
          · by_cases HB82 : a≤82
            · exact FastProof219_82.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB83 : a≤83
              · exact FastProof219_83.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof219_84.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB85 : a≤85
            · exact FastProof219_85.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB86 : a≤86
              · exact FastProof219_86.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof219_87.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB90 : a≤90
          · by_cases HB88 : a≤88
            · exact FastProof219_88.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB89 : a≤89
              · exact FastProof219_89.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof219_90.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB92 : a≤92
            · by_cases HB91 : a≤91
              · exact FastProof219_91.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof219_92.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB93 : a≤93
              · exact FastProof219_93.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof219_94.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB101 : a≤101
        · by_cases HB97 : a≤97
          · by_cases HB95 : a≤95
            · exact FastProof219_95.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB96 : a≤96
              · exact FastProof219_96.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof219_97.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB99 : a≤99
            · by_cases HB98 : a≤98
              · exact FastProof219_98.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof219_99.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB100 : a≤100
              · exact FastProof219_100.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof219_101.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB104 : a≤104
          · by_cases HB102 : a≤102
            · exact FastProof219_102.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB103 : a≤103
              · exact FastProof219_103.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof219_104.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB106 : a≤106
            · by_cases HB105 : a≤105
              · exact FastProof219_105.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof219_106.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB107 : a≤107
              · exact FastProof219_107.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof219_108.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
end A359009.FastOrder219
