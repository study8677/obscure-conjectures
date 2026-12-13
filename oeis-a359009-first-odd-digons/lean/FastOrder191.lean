import FastProof191_1
import FastProof191_2
import FastProof191_3
import FastProof191_4
import FastProof191_5
import FastProof191_6
import FastProof191_7
import FastProof191_8
import FastProof191_9
import FastProof191_10
import FastProof191_11
import FastProof191_12
import FastProof191_13
import FastProof191_14
import FastProof191_15
import FastProof191_16
import FastProof191_17
import FastProof191_18
import FastProof191_19
import FastProof191_20
import FastProof191_21
import FastProof191_22
import FastProof191_23
import FastProof191_24
import FastProof191_25
import FastProof191_26
import FastProof191_27
import FastProof191_28
import FastProof191_29
import FastProof191_30
import FastProof191_31
import FastProof191_32
import FastProof191_33
import FastProof191_34
import FastProof191_35
import FastProof191_36
import FastProof191_37
import FastProof191_38
import FastProof191_39
import FastProof191_40
import FastProof191_41
import FastProof191_42
import FastProof191_43
import FastProof191_44
import FastProof191_45
import FastProof191_46
import FastProof191_47
import FastProof191_48
import FastProof191_49
import FastProof191_50
import FastProof191_51
import FastProof191_52
import FastProof191_53
import FastProof191_54
import FastProof191_55
import FastProof191_56
import FastProof191_57
import FastProof191_58
import FastProof191_59
import FastProof191_60
import FastProof191_61
import FastProof191_62
import FastProof191_63
import FastProof191_64
import FastProof191_65
import FastProof191_66
import FastProof191_67
import FastProof191_68
import FastProof191_69
import FastProof191_70
import FastProof191_71
import FastProof191_72
import FastProof191_73
import FastProof191_74
import FastProof191_75
import FastProof191_76
import FastProof191_77
import FastProof191_78
import FastProof191_79
import FastProof191_80
import FastProof191_81
import FastProof191_82
import FastProof191_83
import FastProof191_84
import FastProof191_85
import FastProof191_86
import FastProof191_87
import FastProof191_88
import FastProof191_89
import FastProof191_90
import FastProof191_91
import FastProof191_92
import FastProof191_93
import FastProof191_94

namespace A359009.FastOrder191
open Lean.Grind Std A401089 ComplexPair OrderedRing OrderedCircle SupportFourier
open PhasePowersReplay FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay Vertices191 FastTree191
set_option maxHeartbeats 2000000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem all_reduced (P : Int→R×R) (O : P 0=(1,0))
    (A : ∀ i j,P (i+j)=cmul (P i) (P j))
    (U : normSq (P 1).1 (P 1).2=1) (Z : (P 191).2=0)
    (H : ∀ i : Int,0<i→i<191→0<(P i).2)
    (a b c : Nat) (La : 0<a) (ab : a<b) (bc : b<c) (cn : c<191)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 191 a b) :
    special a b c=true∨CutOrSingle 191 (fun i=>asPoint (P (2*(i:Int)))) a b c := by
  have V := supports P O A U Z H
  unfold firstLabel at lc
  unfold pastLabel at uc
  have HA : a≤94 := by omega
  by_cases HB47 : a≤47
  · by_cases HB23 : a≤23
    · by_cases HB11 : a≤11
      · by_cases HB5 : a≤5
        · by_cases HB2 : a≤2
          · by_cases HB1 : a≤1
            · exact FastProof191_1.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof191_2.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB3 : a≤3
            · exact FastProof191_3.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB4 : a≤4
              · exact FastProof191_4.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof191_5.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB8 : a≤8
          · by_cases HB6 : a≤6
            · exact FastProof191_6.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB7 : a≤7
              · exact FastProof191_7.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof191_8.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB9 : a≤9
            · exact FastProof191_9.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB10 : a≤10
              · exact FastProof191_10.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof191_11.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB17 : a≤17
        · by_cases HB14 : a≤14
          · by_cases HB12 : a≤12
            · exact FastProof191_12.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB13 : a≤13
              · exact FastProof191_13.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof191_14.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB15 : a≤15
            · exact FastProof191_15.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB16 : a≤16
              · exact FastProof191_16.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof191_17.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB20 : a≤20
          · by_cases HB18 : a≤18
            · exact FastProof191_18.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB19 : a≤19
              · exact FastProof191_19.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof191_20.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB21 : a≤21
            · exact FastProof191_21.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB22 : a≤22
              · exact FastProof191_22.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof191_23.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
    · by_cases HB35 : a≤35
      · by_cases HB29 : a≤29
        · by_cases HB26 : a≤26
          · by_cases HB24 : a≤24
            · exact FastProof191_24.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB25 : a≤25
              · exact FastProof191_25.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof191_26.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB27 : a≤27
            · exact FastProof191_27.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB28 : a≤28
              · exact FastProof191_28.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof191_29.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB32 : a≤32
          · by_cases HB30 : a≤30
            · exact FastProof191_30.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB31 : a≤31
              · exact FastProof191_31.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof191_32.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB33 : a≤33
            · exact FastProof191_33.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB34 : a≤34
              · exact FastProof191_34.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof191_35.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB41 : a≤41
        · by_cases HB38 : a≤38
          · by_cases HB36 : a≤36
            · exact FastProof191_36.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB37 : a≤37
              · exact FastProof191_37.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof191_38.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB39 : a≤39
            · exact FastProof191_39.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB40 : a≤40
              · exact FastProof191_40.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof191_41.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB44 : a≤44
          · by_cases HB42 : a≤42
            · exact FastProof191_42.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB43 : a≤43
              · exact FastProof191_43.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof191_44.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB45 : a≤45
            · exact FastProof191_45.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB46 : a≤46
              · exact FastProof191_46.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof191_47.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
  · by_cases HB70 : a≤70
    · by_cases HB58 : a≤58
      · by_cases HB52 : a≤52
        · by_cases HB49 : a≤49
          · by_cases HB48 : a≤48
            · exact FastProof191_48.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof191_49.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB50 : a≤50
            · exact FastProof191_50.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB51 : a≤51
              · exact FastProof191_51.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof191_52.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB55 : a≤55
          · by_cases HB53 : a≤53
            · exact FastProof191_53.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB54 : a≤54
              · exact FastProof191_54.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof191_55.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB56 : a≤56
            · exact FastProof191_56.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB57 : a≤57
              · exact FastProof191_57.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof191_58.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB64 : a≤64
        · by_cases HB61 : a≤61
          · by_cases HB59 : a≤59
            · exact FastProof191_59.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB60 : a≤60
              · exact FastProof191_60.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof191_61.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB62 : a≤62
            · exact FastProof191_62.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB63 : a≤63
              · exact FastProof191_63.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof191_64.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB67 : a≤67
          · by_cases HB65 : a≤65
            · exact FastProof191_65.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB66 : a≤66
              · exact FastProof191_66.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof191_67.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB68 : a≤68
            · exact FastProof191_68.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB69 : a≤69
              · exact FastProof191_69.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof191_70.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
    · by_cases HB82 : a≤82
      · by_cases HB76 : a≤76
        · by_cases HB73 : a≤73
          · by_cases HB71 : a≤71
            · exact FastProof191_71.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB72 : a≤72
              · exact FastProof191_72.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof191_73.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB74 : a≤74
            · exact FastProof191_74.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB75 : a≤75
              · exact FastProof191_75.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof191_76.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB79 : a≤79
          · by_cases HB77 : a≤77
            · exact FastProof191_77.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB78 : a≤78
              · exact FastProof191_78.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof191_79.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB80 : a≤80
            · exact FastProof191_80.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB81 : a≤81
              · exact FastProof191_81.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof191_82.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB88 : a≤88
        · by_cases HB85 : a≤85
          · by_cases HB83 : a≤83
            · exact FastProof191_83.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB84 : a≤84
              · exact FastProof191_84.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof191_85.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB86 : a≤86
            · exact FastProof191_86.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB87 : a≤87
              · exact FastProof191_87.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof191_88.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB91 : a≤91
          · by_cases HB89 : a≤89
            · exact FastProof191_89.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB90 : a≤90
              · exact FastProof191_90.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof191_91.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB92 : a≤92
            · exact FastProof191_92.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB93 : a≤93
              · exact FastProof191_93.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof191_94.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
end A359009.FastOrder191
