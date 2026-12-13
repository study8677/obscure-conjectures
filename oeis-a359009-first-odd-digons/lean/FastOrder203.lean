import FastProof203_1
import FastProof203_2
import FastProof203_3
import FastProof203_4
import FastProof203_5
import FastProof203_6
import FastProof203_7
import FastProof203_8
import FastProof203_9
import FastProof203_10
import FastProof203_11
import FastProof203_12
import FastProof203_13
import FastProof203_14
import FastProof203_15
import FastProof203_16
import FastProof203_17
import FastProof203_18
import FastProof203_19
import FastProof203_20
import FastProof203_21
import FastProof203_22
import FastProof203_23
import FastProof203_24
import FastProof203_25
import FastProof203_26
import FastProof203_27
import FastProof203_28
import FastProof203_29
import FastProof203_30
import FastProof203_31
import FastProof203_32
import FastProof203_33
import FastProof203_34
import FastProof203_35
import FastProof203_36
import FastProof203_37
import FastProof203_38
import FastProof203_39
import FastProof203_40
import FastProof203_41
import FastProof203_42
import FastProof203_43
import FastProof203_44
import FastProof203_45
import FastProof203_46
import FastProof203_47
import FastProof203_48
import FastProof203_49
import FastProof203_50
import FastProof203_51
import FastProof203_52
import FastProof203_53
import FastProof203_54
import FastProof203_55
import FastProof203_56
import FastProof203_57
import FastProof203_58
import FastProof203_59
import FastProof203_60
import FastProof203_61
import FastProof203_62
import FastProof203_63
import FastProof203_64
import FastProof203_65
import FastProof203_66
import FastProof203_67
import FastProof203_68
import FastProof203_69
import FastProof203_70
import FastProof203_71
import FastProof203_72
import FastProof203_73
import FastProof203_74
import FastProof203_75
import FastProof203_76
import FastProof203_77
import FastProof203_78
import FastProof203_79
import FastProof203_80
import FastProof203_81
import FastProof203_82
import FastProof203_83
import FastProof203_84
import FastProof203_85
import FastProof203_86
import FastProof203_87
import FastProof203_88
import FastProof203_89
import FastProof203_90
import FastProof203_91
import FastProof203_92
import FastProof203_93
import FastProof203_94
import FastProof203_95
import FastProof203_96
import FastProof203_97
import FastProof203_98
import FastProof203_99
import FastProof203_100

namespace A359009.FastOrder203
open Lean.Grind Std A401089 ComplexPair OrderedRing OrderedCircle SupportFourier
open PhasePowersReplay FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay Vertices203 FastTree203
set_option maxHeartbeats 2000000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem all_reduced (P : Int→R×R) (O : P 0=(1,0))
    (A : ∀ i j,P (i+j)=cmul (P i) (P j))
    (U : normSq (P 1).1 (P 1).2=1) (Z : (P 203).2=0)
    (H : ∀ i : Int,0<i→i<203→0<(P i).2)
    (a b c : Nat) (La : 0<a) (ab : a<b) (bc : b<c) (cn : c<203)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 203 a b) :
    special a b c=true∨CutOrSingle 203 (fun i=>asPoint (P (2*(i:Int)))) a b c := by
  have V := supports P O A U Z H
  unfold firstLabel at lc
  unfold pastLabel at uc
  have HA : a≤100 := by omega
  by_cases HB50 : a≤50
  · by_cases HB25 : a≤25
    · by_cases HB12 : a≤12
      · by_cases HB6 : a≤6
        · by_cases HB3 : a≤3
          · by_cases HB1 : a≤1
            · exact FastProof203_1.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB2 : a≤2
              · exact FastProof203_2.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof203_3.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB4 : a≤4
            · exact FastProof203_4.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB5 : a≤5
              · exact FastProof203_5.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof203_6.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB9 : a≤9
          · by_cases HB7 : a≤7
            · exact FastProof203_7.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB8 : a≤8
              · exact FastProof203_8.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof203_9.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB10 : a≤10
            · exact FastProof203_10.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB11 : a≤11
              · exact FastProof203_11.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof203_12.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB18 : a≤18
        · by_cases HB15 : a≤15
          · by_cases HB13 : a≤13
            · exact FastProof203_13.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB14 : a≤14
              · exact FastProof203_14.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof203_15.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB16 : a≤16
            · exact FastProof203_16.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB17 : a≤17
              · exact FastProof203_17.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof203_18.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB21 : a≤21
          · by_cases HB19 : a≤19
            · exact FastProof203_19.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB20 : a≤20
              · exact FastProof203_20.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof203_21.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB23 : a≤23
            · by_cases HB22 : a≤22
              · exact FastProof203_22.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof203_23.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB24 : a≤24
              · exact FastProof203_24.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof203_25.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
    · by_cases HB37 : a≤37
      · by_cases HB31 : a≤31
        · by_cases HB28 : a≤28
          · by_cases HB26 : a≤26
            · exact FastProof203_26.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB27 : a≤27
              · exact FastProof203_27.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof203_28.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB29 : a≤29
            · exact FastProof203_29.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB30 : a≤30
              · exact FastProof203_30.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof203_31.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB34 : a≤34
          · by_cases HB32 : a≤32
            · exact FastProof203_32.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB33 : a≤33
              · exact FastProof203_33.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof203_34.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB35 : a≤35
            · exact FastProof203_35.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB36 : a≤36
              · exact FastProof203_36.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof203_37.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB43 : a≤43
        · by_cases HB40 : a≤40
          · by_cases HB38 : a≤38
            · exact FastProof203_38.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB39 : a≤39
              · exact FastProof203_39.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof203_40.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB41 : a≤41
            · exact FastProof203_41.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB42 : a≤42
              · exact FastProof203_42.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof203_43.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB46 : a≤46
          · by_cases HB44 : a≤44
            · exact FastProof203_44.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB45 : a≤45
              · exact FastProof203_45.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof203_46.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB48 : a≤48
            · by_cases HB47 : a≤47
              · exact FastProof203_47.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof203_48.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB49 : a≤49
              · exact FastProof203_49.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof203_50.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
  · by_cases HB75 : a≤75
    · by_cases HB62 : a≤62
      · by_cases HB56 : a≤56
        · by_cases HB53 : a≤53
          · by_cases HB51 : a≤51
            · exact FastProof203_51.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB52 : a≤52
              · exact FastProof203_52.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof203_53.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB54 : a≤54
            · exact FastProof203_54.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB55 : a≤55
              · exact FastProof203_55.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof203_56.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB59 : a≤59
          · by_cases HB57 : a≤57
            · exact FastProof203_57.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB58 : a≤58
              · exact FastProof203_58.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof203_59.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB60 : a≤60
            · exact FastProof203_60.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB61 : a≤61
              · exact FastProof203_61.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof203_62.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB68 : a≤68
        · by_cases HB65 : a≤65
          · by_cases HB63 : a≤63
            · exact FastProof203_63.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB64 : a≤64
              · exact FastProof203_64.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof203_65.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB66 : a≤66
            · exact FastProof203_66.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB67 : a≤67
              · exact FastProof203_67.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof203_68.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB71 : a≤71
          · by_cases HB69 : a≤69
            · exact FastProof203_69.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB70 : a≤70
              · exact FastProof203_70.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof203_71.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB73 : a≤73
            · by_cases HB72 : a≤72
              · exact FastProof203_72.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof203_73.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB74 : a≤74
              · exact FastProof203_74.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof203_75.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
    · by_cases HB87 : a≤87
      · by_cases HB81 : a≤81
        · by_cases HB78 : a≤78
          · by_cases HB76 : a≤76
            · exact FastProof203_76.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB77 : a≤77
              · exact FastProof203_77.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof203_78.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB79 : a≤79
            · exact FastProof203_79.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB80 : a≤80
              · exact FastProof203_80.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof203_81.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB84 : a≤84
          · by_cases HB82 : a≤82
            · exact FastProof203_82.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB83 : a≤83
              · exact FastProof203_83.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof203_84.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB85 : a≤85
            · exact FastProof203_85.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB86 : a≤86
              · exact FastProof203_86.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof203_87.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB93 : a≤93
        · by_cases HB90 : a≤90
          · by_cases HB88 : a≤88
            · exact FastProof203_88.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB89 : a≤89
              · exact FastProof203_89.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof203_90.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB91 : a≤91
            · exact FastProof203_91.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB92 : a≤92
              · exact FastProof203_92.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof203_93.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB96 : a≤96
          · by_cases HB94 : a≤94
            · exact FastProof203_94.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB95 : a≤95
              · exact FastProof203_95.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof203_96.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB98 : a≤98
            · by_cases HB97 : a≤97
              · exact FastProof203_97.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof203_98.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB99 : a≤99
              · exact FastProof203_99.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof203_100.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
end A359009.FastOrder203
