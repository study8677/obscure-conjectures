import FastProof197_1
import FastProof197_2
import FastProof197_3
import FastProof197_4
import FastProof197_5
import FastProof197_6
import FastProof197_7
import FastProof197_8
import FastProof197_9
import FastProof197_10
import FastProof197_11
import FastProof197_12
import FastProof197_13
import FastProof197_14
import FastProof197_15
import FastProof197_16
import FastProof197_17
import FastProof197_18
import FastProof197_19
import FastProof197_20
import FastProof197_21
import FastProof197_22
import FastProof197_23
import FastProof197_24
import FastProof197_25
import FastProof197_26
import FastProof197_27
import FastProof197_28
import FastProof197_29
import FastProof197_30
import FastProof197_31
import FastProof197_32
import FastProof197_33
import FastProof197_34
import FastProof197_35
import FastProof197_36
import FastProof197_37
import FastProof197_38
import FastProof197_39
import FastProof197_40
import FastProof197_41
import FastProof197_42
import FastProof197_43
import FastProof197_44
import FastProof197_45
import FastProof197_46
import FastProof197_47
import FastProof197_48
import FastProof197_49
import FastProof197_50
import FastProof197_51
import FastProof197_52
import FastProof197_53
import FastProof197_54
import FastProof197_55
import FastProof197_56
import FastProof197_57
import FastProof197_58
import FastProof197_59
import FastProof197_60
import FastProof197_61
import FastProof197_62
import FastProof197_63
import FastProof197_64
import FastProof197_65
import FastProof197_66
import FastProof197_67
import FastProof197_68
import FastProof197_69
import FastProof197_70
import FastProof197_71
import FastProof197_72
import FastProof197_73
import FastProof197_74
import FastProof197_75
import FastProof197_76
import FastProof197_77
import FastProof197_78
import FastProof197_79
import FastProof197_80
import FastProof197_81
import FastProof197_82
import FastProof197_83
import FastProof197_84
import FastProof197_85
import FastProof197_86
import FastProof197_87
import FastProof197_88
import FastProof197_89
import FastProof197_90
import FastProof197_91
import FastProof197_92
import FastProof197_93
import FastProof197_94
import FastProof197_95
import FastProof197_96
import FastProof197_97

namespace A359009.FastOrder197
open Lean.Grind Std A401089 ComplexPair OrderedRing OrderedCircle SupportFourier
open PhasePowersReplay FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay Vertices197 FastTree197
set_option maxHeartbeats 2000000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem all_reduced (P : Int→R×R) (O : P 0=(1,0))
    (A : ∀ i j,P (i+j)=cmul (P i) (P j))
    (U : normSq (P 1).1 (P 1).2=1) (Z : (P 197).2=0)
    (H : ∀ i : Int,0<i→i<197→0<(P i).2)
    (a b c : Nat) (La : 0<a) (ab : a<b) (bc : b<c) (cn : c<197)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 197 a b) :
    special a b c=true∨CutOrSingle 197 (fun i=>asPoint (P (2*(i:Int)))) a b c := by
  have V := supports P O A U Z H
  unfold firstLabel at lc
  unfold pastLabel at uc
  have HA : a≤97 := by omega
  by_cases HB48 : a≤48
  · by_cases HB24 : a≤24
    · by_cases HB12 : a≤12
      · by_cases HB6 : a≤6
        · by_cases HB3 : a≤3
          · by_cases HB1 : a≤1
            · exact FastProof197_1.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB2 : a≤2
              · exact FastProof197_2.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof197_3.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB4 : a≤4
            · exact FastProof197_4.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB5 : a≤5
              · exact FastProof197_5.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof197_6.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB9 : a≤9
          · by_cases HB7 : a≤7
            · exact FastProof197_7.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB8 : a≤8
              · exact FastProof197_8.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof197_9.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB10 : a≤10
            · exact FastProof197_10.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB11 : a≤11
              · exact FastProof197_11.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof197_12.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB18 : a≤18
        · by_cases HB15 : a≤15
          · by_cases HB13 : a≤13
            · exact FastProof197_13.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB14 : a≤14
              · exact FastProof197_14.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof197_15.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB16 : a≤16
            · exact FastProof197_16.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB17 : a≤17
              · exact FastProof197_17.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof197_18.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB21 : a≤21
          · by_cases HB19 : a≤19
            · exact FastProof197_19.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB20 : a≤20
              · exact FastProof197_20.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof197_21.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB22 : a≤22
            · exact FastProof197_22.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB23 : a≤23
              · exact FastProof197_23.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof197_24.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
    · by_cases HB36 : a≤36
      · by_cases HB30 : a≤30
        · by_cases HB27 : a≤27
          · by_cases HB25 : a≤25
            · exact FastProof197_25.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB26 : a≤26
              · exact FastProof197_26.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof197_27.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB28 : a≤28
            · exact FastProof197_28.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB29 : a≤29
              · exact FastProof197_29.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof197_30.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB33 : a≤33
          · by_cases HB31 : a≤31
            · exact FastProof197_31.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB32 : a≤32
              · exact FastProof197_32.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof197_33.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB34 : a≤34
            · exact FastProof197_34.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB35 : a≤35
              · exact FastProof197_35.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof197_36.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB42 : a≤42
        · by_cases HB39 : a≤39
          · by_cases HB37 : a≤37
            · exact FastProof197_37.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB38 : a≤38
              · exact FastProof197_38.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof197_39.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB40 : a≤40
            · exact FastProof197_40.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB41 : a≤41
              · exact FastProof197_41.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof197_42.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB45 : a≤45
          · by_cases HB43 : a≤43
            · exact FastProof197_43.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB44 : a≤44
              · exact FastProof197_44.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof197_45.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB46 : a≤46
            · exact FastProof197_46.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB47 : a≤47
              · exact FastProof197_47.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof197_48.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
  · by_cases HB72 : a≤72
    · by_cases HB60 : a≤60
      · by_cases HB54 : a≤54
        · by_cases HB51 : a≤51
          · by_cases HB49 : a≤49
            · exact FastProof197_49.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB50 : a≤50
              · exact FastProof197_50.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof197_51.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB52 : a≤52
            · exact FastProof197_52.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB53 : a≤53
              · exact FastProof197_53.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof197_54.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB57 : a≤57
          · by_cases HB55 : a≤55
            · exact FastProof197_55.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB56 : a≤56
              · exact FastProof197_56.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof197_57.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB58 : a≤58
            · exact FastProof197_58.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB59 : a≤59
              · exact FastProof197_59.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof197_60.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB66 : a≤66
        · by_cases HB63 : a≤63
          · by_cases HB61 : a≤61
            · exact FastProof197_61.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB62 : a≤62
              · exact FastProof197_62.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof197_63.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB64 : a≤64
            · exact FastProof197_64.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB65 : a≤65
              · exact FastProof197_65.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof197_66.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB69 : a≤69
          · by_cases HB67 : a≤67
            · exact FastProof197_67.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB68 : a≤68
              · exact FastProof197_68.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof197_69.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB70 : a≤70
            · exact FastProof197_70.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB71 : a≤71
              · exact FastProof197_71.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof197_72.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
    · by_cases HB84 : a≤84
      · by_cases HB78 : a≤78
        · by_cases HB75 : a≤75
          · by_cases HB73 : a≤73
            · exact FastProof197_73.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB74 : a≤74
              · exact FastProof197_74.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof197_75.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB76 : a≤76
            · exact FastProof197_76.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB77 : a≤77
              · exact FastProof197_77.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof197_78.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB81 : a≤81
          · by_cases HB79 : a≤79
            · exact FastProof197_79.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB80 : a≤80
              · exact FastProof197_80.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof197_81.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB82 : a≤82
            · exact FastProof197_82.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB83 : a≤83
              · exact FastProof197_83.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof197_84.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB90 : a≤90
        · by_cases HB87 : a≤87
          · by_cases HB85 : a≤85
            · exact FastProof197_85.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB86 : a≤86
              · exact FastProof197_86.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof197_87.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB88 : a≤88
            · exact FastProof197_88.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB89 : a≤89
              · exact FastProof197_89.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof197_90.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB93 : a≤93
          · by_cases HB91 : a≤91
            · exact FastProof197_91.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB92 : a≤92
              · exact FastProof197_92.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof197_93.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB95 : a≤95
            · by_cases HB94 : a≤94
              · exact FastProof197_94.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof197_95.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB96 : a≤96
              · exact FastProof197_96.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof197_97.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
end A359009.FastOrder197
