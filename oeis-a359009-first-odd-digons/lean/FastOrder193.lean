import FastProof193_1
import FastProof193_2
import FastProof193_3
import FastProof193_4
import FastProof193_5
import FastProof193_6
import FastProof193_7
import FastProof193_8
import FastProof193_9
import FastProof193_10
import FastProof193_11
import FastProof193_12
import FastProof193_13
import FastProof193_14
import FastProof193_15
import FastProof193_16
import FastProof193_17
import FastProof193_18
import FastProof193_19
import FastProof193_20
import FastProof193_21
import FastProof193_22
import FastProof193_23
import FastProof193_24
import FastProof193_25
import FastProof193_26
import FastProof193_27
import FastProof193_28
import FastProof193_29
import FastProof193_30
import FastProof193_31
import FastProof193_32
import FastProof193_33
import FastProof193_34
import FastProof193_35
import FastProof193_36
import FastProof193_37
import FastProof193_38
import FastProof193_39
import FastProof193_40
import FastProof193_41
import FastProof193_42
import FastProof193_43
import FastProof193_44
import FastProof193_45
import FastProof193_46
import FastProof193_47
import FastProof193_48
import FastProof193_49
import FastProof193_50
import FastProof193_51
import FastProof193_52
import FastProof193_53
import FastProof193_54
import FastProof193_55
import FastProof193_56
import FastProof193_57
import FastProof193_58
import FastProof193_59
import FastProof193_60
import FastProof193_61
import FastProof193_62
import FastProof193_63
import FastProof193_64
import FastProof193_65
import FastProof193_66
import FastProof193_67
import FastProof193_68
import FastProof193_69
import FastProof193_70
import FastProof193_71
import FastProof193_72
import FastProof193_73
import FastProof193_74
import FastProof193_75
import FastProof193_76
import FastProof193_77
import FastProof193_78
import FastProof193_79
import FastProof193_80
import FastProof193_81
import FastProof193_82
import FastProof193_83
import FastProof193_84
import FastProof193_85
import FastProof193_86
import FastProof193_87
import FastProof193_88
import FastProof193_89
import FastProof193_90
import FastProof193_91
import FastProof193_92
import FastProof193_93
import FastProof193_94
import FastProof193_95

namespace A359009.FastOrder193
open Lean.Grind Std A401089 ComplexPair OrderedRing OrderedCircle SupportFourier
open PhasePowersReplay FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay Vertices193 FastTree193
set_option maxHeartbeats 2000000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem all_reduced (P : Int→R×R) (O : P 0=(1,0))
    (A : ∀ i j,P (i+j)=cmul (P i) (P j))
    (U : normSq (P 1).1 (P 1).2=1) (Z : (P 193).2=0)
    (H : ∀ i : Int,0<i→i<193→0<(P i).2)
    (a b c : Nat) (La : 0<a) (ab : a<b) (bc : b<c) (cn : c<193)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 193 a b) :
    special a b c=true∨CutOrSingle 193 (fun i=>asPoint (P (2*(i:Int)))) a b c := by
  have V := supports P O A U Z H
  unfold firstLabel at lc
  unfold pastLabel at uc
  have HA : a≤95 := by omega
  by_cases HB47 : a≤47
  · by_cases HB23 : a≤23
    · by_cases HB11 : a≤11
      · by_cases HB5 : a≤5
        · by_cases HB2 : a≤2
          · by_cases HB1 : a≤1
            · exact FastProof193_1.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof193_2.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB3 : a≤3
            · exact FastProof193_3.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB4 : a≤4
              · exact FastProof193_4.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof193_5.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB8 : a≤8
          · by_cases HB6 : a≤6
            · exact FastProof193_6.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB7 : a≤7
              · exact FastProof193_7.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof193_8.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB9 : a≤9
            · exact FastProof193_9.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB10 : a≤10
              · exact FastProof193_10.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof193_11.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB17 : a≤17
        · by_cases HB14 : a≤14
          · by_cases HB12 : a≤12
            · exact FastProof193_12.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB13 : a≤13
              · exact FastProof193_13.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof193_14.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB15 : a≤15
            · exact FastProof193_15.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB16 : a≤16
              · exact FastProof193_16.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof193_17.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB20 : a≤20
          · by_cases HB18 : a≤18
            · exact FastProof193_18.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB19 : a≤19
              · exact FastProof193_19.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof193_20.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB21 : a≤21
            · exact FastProof193_21.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB22 : a≤22
              · exact FastProof193_22.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof193_23.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
    · by_cases HB35 : a≤35
      · by_cases HB29 : a≤29
        · by_cases HB26 : a≤26
          · by_cases HB24 : a≤24
            · exact FastProof193_24.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB25 : a≤25
              · exact FastProof193_25.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof193_26.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB27 : a≤27
            · exact FastProof193_27.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB28 : a≤28
              · exact FastProof193_28.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof193_29.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB32 : a≤32
          · by_cases HB30 : a≤30
            · exact FastProof193_30.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB31 : a≤31
              · exact FastProof193_31.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof193_32.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB33 : a≤33
            · exact FastProof193_33.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB34 : a≤34
              · exact FastProof193_34.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof193_35.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB41 : a≤41
        · by_cases HB38 : a≤38
          · by_cases HB36 : a≤36
            · exact FastProof193_36.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB37 : a≤37
              · exact FastProof193_37.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof193_38.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB39 : a≤39
            · exact FastProof193_39.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB40 : a≤40
              · exact FastProof193_40.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof193_41.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB44 : a≤44
          · by_cases HB42 : a≤42
            · exact FastProof193_42.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB43 : a≤43
              · exact FastProof193_43.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof193_44.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB45 : a≤45
            · exact FastProof193_45.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB46 : a≤46
              · exact FastProof193_46.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof193_47.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
  · by_cases HB71 : a≤71
    · by_cases HB59 : a≤59
      · by_cases HB53 : a≤53
        · by_cases HB50 : a≤50
          · by_cases HB48 : a≤48
            · exact FastProof193_48.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB49 : a≤49
              · exact FastProof193_49.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof193_50.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB51 : a≤51
            · exact FastProof193_51.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB52 : a≤52
              · exact FastProof193_52.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof193_53.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB56 : a≤56
          · by_cases HB54 : a≤54
            · exact FastProof193_54.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB55 : a≤55
              · exact FastProof193_55.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof193_56.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB57 : a≤57
            · exact FastProof193_57.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB58 : a≤58
              · exact FastProof193_58.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof193_59.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB65 : a≤65
        · by_cases HB62 : a≤62
          · by_cases HB60 : a≤60
            · exact FastProof193_60.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB61 : a≤61
              · exact FastProof193_61.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof193_62.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB63 : a≤63
            · exact FastProof193_63.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB64 : a≤64
              · exact FastProof193_64.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof193_65.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB68 : a≤68
          · by_cases HB66 : a≤66
            · exact FastProof193_66.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB67 : a≤67
              · exact FastProof193_67.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof193_68.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB69 : a≤69
            · exact FastProof193_69.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB70 : a≤70
              · exact FastProof193_70.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof193_71.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
    · by_cases HB83 : a≤83
      · by_cases HB77 : a≤77
        · by_cases HB74 : a≤74
          · by_cases HB72 : a≤72
            · exact FastProof193_72.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB73 : a≤73
              · exact FastProof193_73.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof193_74.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB75 : a≤75
            · exact FastProof193_75.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB76 : a≤76
              · exact FastProof193_76.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof193_77.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB80 : a≤80
          · by_cases HB78 : a≤78
            · exact FastProof193_78.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB79 : a≤79
              · exact FastProof193_79.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof193_80.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB81 : a≤81
            · exact FastProof193_81.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB82 : a≤82
              · exact FastProof193_82.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof193_83.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB89 : a≤89
        · by_cases HB86 : a≤86
          · by_cases HB84 : a≤84
            · exact FastProof193_84.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB85 : a≤85
              · exact FastProof193_85.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof193_86.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB87 : a≤87
            · exact FastProof193_87.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB88 : a≤88
              · exact FastProof193_88.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof193_89.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB92 : a≤92
          · by_cases HB90 : a≤90
            · exact FastProof193_90.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB91 : a≤91
              · exact FastProof193_91.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof193_92.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB93 : a≤93
            · exact FastProof193_93.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB94 : a≤94
              · exact FastProof193_94.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof193_95.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
end A359009.FastOrder193
