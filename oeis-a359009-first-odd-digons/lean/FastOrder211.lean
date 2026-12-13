import FastProof211_1
import FastProof211_2
import FastProof211_3
import FastProof211_4
import FastProof211_5
import FastProof211_6
import FastProof211_7
import FastProof211_8
import FastProof211_9
import FastProof211_10
import FastProof211_11
import FastProof211_12
import FastProof211_13
import FastProof211_14
import FastProof211_15
import FastProof211_16
import FastProof211_17
import FastProof211_18
import FastProof211_19
import FastProof211_20
import FastProof211_21
import FastProof211_22
import FastProof211_23
import FastProof211_24
import FastProof211_25
import FastProof211_26
import FastProof211_27
import FastProof211_28
import FastProof211_29
import FastProof211_30
import FastProof211_31
import FastProof211_32
import FastProof211_33
import FastProof211_34
import FastProof211_35
import FastProof211_36
import FastProof211_37
import FastProof211_38
import FastProof211_39
import FastProof211_40
import FastProof211_41
import FastProof211_42
import FastProof211_43
import FastProof211_44
import FastProof211_45
import FastProof211_46
import FastProof211_47
import FastProof211_48
import FastProof211_49
import FastProof211_50
import FastProof211_51
import FastProof211_52
import FastProof211_53
import FastProof211_54
import FastProof211_55
import FastProof211_56
import FastProof211_57
import FastProof211_58
import FastProof211_59
import FastProof211_60
import FastProof211_61
import FastProof211_62
import FastProof211_63
import FastProof211_64
import FastProof211_65
import FastProof211_66
import FastProof211_67
import FastProof211_68
import FastProof211_69
import FastProof211_70
import FastProof211_71
import FastProof211_72
import FastProof211_73
import FastProof211_74
import FastProof211_75
import FastProof211_76
import FastProof211_77
import FastProof211_78
import FastProof211_79
import FastProof211_80
import FastProof211_81
import FastProof211_82
import FastProof211_83
import FastProof211_84
import FastProof211_85
import FastProof211_86
import FastProof211_87
import FastProof211_88
import FastProof211_89
import FastProof211_90
import FastProof211_91
import FastProof211_92
import FastProof211_93
import FastProof211_94
import FastProof211_95
import FastProof211_96
import FastProof211_97
import FastProof211_98
import FastProof211_99
import FastProof211_100
import FastProof211_101
import FastProof211_102
import FastProof211_103
import FastProof211_104

namespace A359009.FastOrder211
open Lean.Grind Std A401089 ComplexPair OrderedRing OrderedCircle SupportFourier
open PhasePowersReplay FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay Vertices211 FastTree211
set_option maxHeartbeats 2000000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem all_reduced (P : Int→R×R) (O : P 0=(1,0))
    (A : ∀ i j,P (i+j)=cmul (P i) (P j))
    (U : normSq (P 1).1 (P 1).2=1) (Z : (P 211).2=0)
    (H : ∀ i : Int,0<i→i<211→0<(P i).2)
    (a b c : Nat) (La : 0<a) (ab : a<b) (bc : b<c) (cn : c<211)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 211 a b) :
    special a b c=true∨CutOrSingle 211 (fun i=>asPoint (P (2*(i:Int)))) a b c := by
  have V := supports P O A U Z H
  unfold firstLabel at lc
  unfold pastLabel at uc
  have HA : a≤104 := by omega
  by_cases HB52 : a≤52
  · by_cases HB26 : a≤26
    · by_cases HB13 : a≤13
      · by_cases HB6 : a≤6
        · by_cases HB3 : a≤3
          · by_cases HB1 : a≤1
            · exact FastProof211_1.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB2 : a≤2
              · exact FastProof211_2.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof211_3.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB4 : a≤4
            · exact FastProof211_4.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB5 : a≤5
              · exact FastProof211_5.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof211_6.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB9 : a≤9
          · by_cases HB7 : a≤7
            · exact FastProof211_7.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB8 : a≤8
              · exact FastProof211_8.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof211_9.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB11 : a≤11
            · by_cases HB10 : a≤10
              · exact FastProof211_10.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof211_11.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB12 : a≤12
              · exact FastProof211_12.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof211_13.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB19 : a≤19
        · by_cases HB16 : a≤16
          · by_cases HB14 : a≤14
            · exact FastProof211_14.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB15 : a≤15
              · exact FastProof211_15.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof211_16.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB17 : a≤17
            · exact FastProof211_17.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB18 : a≤18
              · exact FastProof211_18.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof211_19.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB22 : a≤22
          · by_cases HB20 : a≤20
            · exact FastProof211_20.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB21 : a≤21
              · exact FastProof211_21.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof211_22.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB24 : a≤24
            · by_cases HB23 : a≤23
              · exact FastProof211_23.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof211_24.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB25 : a≤25
              · exact FastProof211_25.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof211_26.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
    · by_cases HB39 : a≤39
      · by_cases HB32 : a≤32
        · by_cases HB29 : a≤29
          · by_cases HB27 : a≤27
            · exact FastProof211_27.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB28 : a≤28
              · exact FastProof211_28.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof211_29.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB30 : a≤30
            · exact FastProof211_30.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB31 : a≤31
              · exact FastProof211_31.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof211_32.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB35 : a≤35
          · by_cases HB33 : a≤33
            · exact FastProof211_33.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB34 : a≤34
              · exact FastProof211_34.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof211_35.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB37 : a≤37
            · by_cases HB36 : a≤36
              · exact FastProof211_36.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof211_37.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB38 : a≤38
              · exact FastProof211_38.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof211_39.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB45 : a≤45
        · by_cases HB42 : a≤42
          · by_cases HB40 : a≤40
            · exact FastProof211_40.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB41 : a≤41
              · exact FastProof211_41.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof211_42.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB43 : a≤43
            · exact FastProof211_43.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB44 : a≤44
              · exact FastProof211_44.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof211_45.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB48 : a≤48
          · by_cases HB46 : a≤46
            · exact FastProof211_46.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB47 : a≤47
              · exact FastProof211_47.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof211_48.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB50 : a≤50
            · by_cases HB49 : a≤49
              · exact FastProof211_49.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof211_50.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB51 : a≤51
              · exact FastProof211_51.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof211_52.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
  · by_cases HB78 : a≤78
    · by_cases HB65 : a≤65
      · by_cases HB58 : a≤58
        · by_cases HB55 : a≤55
          · by_cases HB53 : a≤53
            · exact FastProof211_53.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB54 : a≤54
              · exact FastProof211_54.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof211_55.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB56 : a≤56
            · exact FastProof211_56.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB57 : a≤57
              · exact FastProof211_57.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof211_58.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB61 : a≤61
          · by_cases HB59 : a≤59
            · exact FastProof211_59.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB60 : a≤60
              · exact FastProof211_60.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof211_61.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB63 : a≤63
            · by_cases HB62 : a≤62
              · exact FastProof211_62.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof211_63.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB64 : a≤64
              · exact FastProof211_64.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof211_65.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB71 : a≤71
        · by_cases HB68 : a≤68
          · by_cases HB66 : a≤66
            · exact FastProof211_66.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB67 : a≤67
              · exact FastProof211_67.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof211_68.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB69 : a≤69
            · exact FastProof211_69.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB70 : a≤70
              · exact FastProof211_70.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof211_71.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB74 : a≤74
          · by_cases HB72 : a≤72
            · exact FastProof211_72.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB73 : a≤73
              · exact FastProof211_73.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof211_74.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB76 : a≤76
            · by_cases HB75 : a≤75
              · exact FastProof211_75.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof211_76.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB77 : a≤77
              · exact FastProof211_77.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof211_78.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
    · by_cases HB91 : a≤91
      · by_cases HB84 : a≤84
        · by_cases HB81 : a≤81
          · by_cases HB79 : a≤79
            · exact FastProof211_79.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB80 : a≤80
              · exact FastProof211_80.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof211_81.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB82 : a≤82
            · exact FastProof211_82.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB83 : a≤83
              · exact FastProof211_83.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof211_84.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB87 : a≤87
          · by_cases HB85 : a≤85
            · exact FastProof211_85.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB86 : a≤86
              · exact FastProof211_86.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof211_87.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB89 : a≤89
            · by_cases HB88 : a≤88
              · exact FastProof211_88.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof211_89.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB90 : a≤90
              · exact FastProof211_90.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof211_91.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB97 : a≤97
        · by_cases HB94 : a≤94
          · by_cases HB92 : a≤92
            · exact FastProof211_92.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB93 : a≤93
              · exact FastProof211_93.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof211_94.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB95 : a≤95
            · exact FastProof211_95.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB96 : a≤96
              · exact FastProof211_96.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof211_97.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB100 : a≤100
          · by_cases HB98 : a≤98
            · exact FastProof211_98.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB99 : a≤99
              · exact FastProof211_99.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof211_100.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB102 : a≤102
            · by_cases HB101 : a≤101
              · exact FastProof211_101.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof211_102.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB103 : a≤103
              · exact FastProof211_103.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof211_104.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
end A359009.FastOrder211
