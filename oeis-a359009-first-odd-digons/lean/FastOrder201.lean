import FastProof201_1
import FastProof201_2
import FastProof201_3
import FastProof201_4
import FastProof201_5
import FastProof201_6
import FastProof201_7
import FastProof201_8
import FastProof201_9
import FastProof201_10
import FastProof201_11
import FastProof201_12
import FastProof201_13
import FastProof201_14
import FastProof201_15
import FastProof201_16
import FastProof201_17
import FastProof201_18
import FastProof201_19
import FastProof201_20
import FastProof201_21
import FastProof201_22
import FastProof201_23
import FastProof201_24
import FastProof201_25
import FastProof201_26
import FastProof201_27
import FastProof201_28
import FastProof201_29
import FastProof201_30
import FastProof201_31
import FastProof201_32
import FastProof201_33
import FastProof201_34
import FastProof201_35
import FastProof201_36
import FastProof201_37
import FastProof201_38
import FastProof201_39
import FastProof201_40
import FastProof201_41
import FastProof201_42
import FastProof201_43
import FastProof201_44
import FastProof201_45
import FastProof201_46
import FastProof201_47
import FastProof201_48
import FastProof201_49
import FastProof201_50
import FastProof201_51
import FastProof201_52
import FastProof201_53
import FastProof201_54
import FastProof201_55
import FastProof201_56
import FastProof201_57
import FastProof201_58
import FastProof201_59
import FastProof201_60
import FastProof201_61
import FastProof201_62
import FastProof201_63
import FastProof201_64
import FastProof201_65
import FastProof201_66
import FastProof201_67
import FastProof201_68
import FastProof201_69
import FastProof201_70
import FastProof201_71
import FastProof201_72
import FastProof201_73
import FastProof201_74
import FastProof201_75
import FastProof201_76
import FastProof201_77
import FastProof201_78
import FastProof201_79
import FastProof201_80
import FastProof201_81
import FastProof201_82
import FastProof201_83
import FastProof201_84
import FastProof201_85
import FastProof201_86
import FastProof201_87
import FastProof201_88
import FastProof201_89
import FastProof201_90
import FastProof201_91
import FastProof201_92
import FastProof201_93
import FastProof201_94
import FastProof201_95
import FastProof201_96
import FastProof201_97
import FastProof201_98
import FastProof201_99

namespace A359009.FastOrder201
open Lean.Grind Std A401089 ComplexPair OrderedRing OrderedCircle SupportFourier
open PhasePowersReplay FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay Vertices201 FastTree201
set_option maxHeartbeats 2000000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem all_reduced (P : Int→R×R) (O : P 0=(1,0))
    (A : ∀ i j,P (i+j)=cmul (P i) (P j))
    (U : normSq (P 1).1 (P 1).2=1) (Z : (P 201).2=0)
    (H : ∀ i : Int,0<i→i<201→0<(P i).2)
    (a b c : Nat) (La : 0<a) (ab : a<b) (bc : b<c) (cn : c<201)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 201 a b) :
    special a b c=true∨CutOrSingle 201 (fun i=>asPoint (P (2*(i:Int)))) a b c := by
  have V := supports P O A U Z H
  unfold firstLabel at lc
  unfold pastLabel at uc
  have HA : a≤99 := by omega
  by_cases HB49 : a≤49
  · by_cases HB24 : a≤24
    · by_cases HB12 : a≤12
      · by_cases HB6 : a≤6
        · by_cases HB3 : a≤3
          · by_cases HB1 : a≤1
            · exact FastProof201_1.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB2 : a≤2
              · exact FastProof201_2.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof201_3.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB4 : a≤4
            · exact FastProof201_4.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB5 : a≤5
              · exact FastProof201_5.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof201_6.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB9 : a≤9
          · by_cases HB7 : a≤7
            · exact FastProof201_7.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB8 : a≤8
              · exact FastProof201_8.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof201_9.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB10 : a≤10
            · exact FastProof201_10.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB11 : a≤11
              · exact FastProof201_11.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof201_12.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB18 : a≤18
        · by_cases HB15 : a≤15
          · by_cases HB13 : a≤13
            · exact FastProof201_13.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB14 : a≤14
              · exact FastProof201_14.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof201_15.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB16 : a≤16
            · exact FastProof201_16.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB17 : a≤17
              · exact FastProof201_17.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof201_18.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB21 : a≤21
          · by_cases HB19 : a≤19
            · exact FastProof201_19.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB20 : a≤20
              · exact FastProof201_20.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof201_21.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB22 : a≤22
            · exact FastProof201_22.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB23 : a≤23
              · exact FastProof201_23.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof201_24.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
    · by_cases HB36 : a≤36
      · by_cases HB30 : a≤30
        · by_cases HB27 : a≤27
          · by_cases HB25 : a≤25
            · exact FastProof201_25.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB26 : a≤26
              · exact FastProof201_26.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof201_27.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB28 : a≤28
            · exact FastProof201_28.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB29 : a≤29
              · exact FastProof201_29.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof201_30.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB33 : a≤33
          · by_cases HB31 : a≤31
            · exact FastProof201_31.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB32 : a≤32
              · exact FastProof201_32.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof201_33.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB34 : a≤34
            · exact FastProof201_34.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB35 : a≤35
              · exact FastProof201_35.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof201_36.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB42 : a≤42
        · by_cases HB39 : a≤39
          · by_cases HB37 : a≤37
            · exact FastProof201_37.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB38 : a≤38
              · exact FastProof201_38.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof201_39.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB40 : a≤40
            · exact FastProof201_40.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB41 : a≤41
              · exact FastProof201_41.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof201_42.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB45 : a≤45
          · by_cases HB43 : a≤43
            · exact FastProof201_43.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB44 : a≤44
              · exact FastProof201_44.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof201_45.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB47 : a≤47
            · by_cases HB46 : a≤46
              · exact FastProof201_46.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof201_47.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB48 : a≤48
              · exact FastProof201_48.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof201_49.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
  · by_cases HB74 : a≤74
    · by_cases HB61 : a≤61
      · by_cases HB55 : a≤55
        · by_cases HB52 : a≤52
          · by_cases HB50 : a≤50
            · exact FastProof201_50.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB51 : a≤51
              · exact FastProof201_51.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof201_52.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB53 : a≤53
            · exact FastProof201_53.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB54 : a≤54
              · exact FastProof201_54.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof201_55.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB58 : a≤58
          · by_cases HB56 : a≤56
            · exact FastProof201_56.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB57 : a≤57
              · exact FastProof201_57.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof201_58.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB59 : a≤59
            · exact FastProof201_59.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB60 : a≤60
              · exact FastProof201_60.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof201_61.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB67 : a≤67
        · by_cases HB64 : a≤64
          · by_cases HB62 : a≤62
            · exact FastProof201_62.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB63 : a≤63
              · exact FastProof201_63.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof201_64.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB65 : a≤65
            · exact FastProof201_65.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB66 : a≤66
              · exact FastProof201_66.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof201_67.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB70 : a≤70
          · by_cases HB68 : a≤68
            · exact FastProof201_68.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB69 : a≤69
              · exact FastProof201_69.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof201_70.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB72 : a≤72
            · by_cases HB71 : a≤71
              · exact FastProof201_71.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof201_72.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB73 : a≤73
              · exact FastProof201_73.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof201_74.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
    · by_cases HB86 : a≤86
      · by_cases HB80 : a≤80
        · by_cases HB77 : a≤77
          · by_cases HB75 : a≤75
            · exact FastProof201_75.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB76 : a≤76
              · exact FastProof201_76.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof201_77.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB78 : a≤78
            · exact FastProof201_78.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB79 : a≤79
              · exact FastProof201_79.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof201_80.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB83 : a≤83
          · by_cases HB81 : a≤81
            · exact FastProof201_81.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB82 : a≤82
              · exact FastProof201_82.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof201_83.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB84 : a≤84
            · exact FastProof201_84.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB85 : a≤85
              · exact FastProof201_85.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof201_86.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB92 : a≤92
        · by_cases HB89 : a≤89
          · by_cases HB87 : a≤87
            · exact FastProof201_87.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB88 : a≤88
              · exact FastProof201_88.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof201_89.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB90 : a≤90
            · exact FastProof201_90.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB91 : a≤91
              · exact FastProof201_91.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof201_92.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB95 : a≤95
          · by_cases HB93 : a≤93
            · exact FastProof201_93.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB94 : a≤94
              · exact FastProof201_94.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof201_95.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB97 : a≤97
            · by_cases HB96 : a≤96
              · exact FastProof201_96.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof201_97.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB98 : a≤98
              · exact FastProof201_98.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof201_99.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
end A359009.FastOrder201
