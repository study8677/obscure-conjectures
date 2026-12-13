import FastProof195_1
import FastProof195_2
import FastProof195_3
import FastProof195_4
import FastProof195_5
import FastProof195_6
import FastProof195_7
import FastProof195_8
import FastProof195_9
import FastProof195_10
import FastProof195_11
import FastProof195_12
import FastProof195_13
import FastProof195_14
import FastProof195_15
import FastProof195_16
import FastProof195_17
import FastProof195_18
import FastProof195_19
import FastProof195_20
import FastProof195_21
import FastProof195_22
import FastProof195_23
import FastProof195_24
import FastProof195_25
import FastProof195_26
import FastProof195_27
import FastProof195_28
import FastProof195_29
import FastProof195_30
import FastProof195_31
import FastProof195_32
import FastProof195_33
import FastProof195_34
import FastProof195_35
import FastProof195_36
import FastProof195_37
import FastProof195_38
import FastProof195_39
import FastProof195_40
import FastProof195_41
import FastProof195_42
import FastProof195_43
import FastProof195_44
import FastProof195_45
import FastProof195_46
import FastProof195_47
import FastProof195_48
import FastProof195_49
import FastProof195_50
import FastProof195_51
import FastProof195_52
import FastProof195_53
import FastProof195_54
import FastProof195_55
import FastProof195_56
import FastProof195_57
import FastProof195_58
import FastProof195_59
import FastProof195_60
import FastProof195_61
import FastProof195_62
import FastProof195_63
import FastProof195_64
import FastProof195_65
import FastProof195_66
import FastProof195_67
import FastProof195_68
import FastProof195_69
import FastProof195_70
import FastProof195_71
import FastProof195_72
import FastProof195_73
import FastProof195_74
import FastProof195_75
import FastProof195_76
import FastProof195_77
import FastProof195_78
import FastProof195_79
import FastProof195_80
import FastProof195_81
import FastProof195_82
import FastProof195_83
import FastProof195_84
import FastProof195_85
import FastProof195_86
import FastProof195_87
import FastProof195_88
import FastProof195_89
import FastProof195_90
import FastProof195_91
import FastProof195_92
import FastProof195_93
import FastProof195_94
import FastProof195_95
import FastProof195_96

namespace A359009.FastOrder195
open Lean.Grind Std A401089 ComplexPair OrderedRing OrderedCircle SupportFourier
open PhasePowersReplay FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay Vertices195 FastTree195
set_option maxHeartbeats 2000000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem all_reduced (P : Int→R×R) (O : P 0=(1,0))
    (A : ∀ i j,P (i+j)=cmul (P i) (P j))
    (U : normSq (P 1).1 (P 1).2=1) (Z : (P 195).2=0)
    (H : ∀ i : Int,0<i→i<195→0<(P i).2)
    (a b c : Nat) (La : 0<a) (ab : a<b) (bc : b<c) (cn : c<195)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 195 a b) :
    special a b c=true∨CutOrSingle 195 (fun i=>asPoint (P (2*(i:Int)))) a b c := by
  have V := supports P O A U Z H
  unfold firstLabel at lc
  unfold pastLabel at uc
  have HA : a≤96 := by omega
  by_cases HB48 : a≤48
  · by_cases HB24 : a≤24
    · by_cases HB12 : a≤12
      · by_cases HB6 : a≤6
        · by_cases HB3 : a≤3
          · by_cases HB1 : a≤1
            · exact FastProof195_1.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB2 : a≤2
              · exact FastProof195_2.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof195_3.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB4 : a≤4
            · exact FastProof195_4.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB5 : a≤5
              · exact FastProof195_5.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof195_6.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB9 : a≤9
          · by_cases HB7 : a≤7
            · exact FastProof195_7.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB8 : a≤8
              · exact FastProof195_8.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof195_9.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB10 : a≤10
            · exact FastProof195_10.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB11 : a≤11
              · exact FastProof195_11.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof195_12.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB18 : a≤18
        · by_cases HB15 : a≤15
          · by_cases HB13 : a≤13
            · exact FastProof195_13.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB14 : a≤14
              · exact FastProof195_14.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof195_15.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB16 : a≤16
            · exact FastProof195_16.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB17 : a≤17
              · exact FastProof195_17.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof195_18.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB21 : a≤21
          · by_cases HB19 : a≤19
            · exact FastProof195_19.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB20 : a≤20
              · exact FastProof195_20.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof195_21.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB22 : a≤22
            · exact FastProof195_22.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB23 : a≤23
              · exact FastProof195_23.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof195_24.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
    · by_cases HB36 : a≤36
      · by_cases HB30 : a≤30
        · by_cases HB27 : a≤27
          · by_cases HB25 : a≤25
            · exact FastProof195_25.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB26 : a≤26
              · exact FastProof195_26.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof195_27.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB28 : a≤28
            · exact FastProof195_28.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB29 : a≤29
              · exact FastProof195_29.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof195_30.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB33 : a≤33
          · by_cases HB31 : a≤31
            · exact FastProof195_31.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB32 : a≤32
              · exact FastProof195_32.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof195_33.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB34 : a≤34
            · exact FastProof195_34.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB35 : a≤35
              · exact FastProof195_35.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof195_36.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB42 : a≤42
        · by_cases HB39 : a≤39
          · by_cases HB37 : a≤37
            · exact FastProof195_37.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB38 : a≤38
              · exact FastProof195_38.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof195_39.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB40 : a≤40
            · exact FastProof195_40.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB41 : a≤41
              · exact FastProof195_41.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof195_42.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB45 : a≤45
          · by_cases HB43 : a≤43
            · exact FastProof195_43.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB44 : a≤44
              · exact FastProof195_44.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof195_45.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB46 : a≤46
            · exact FastProof195_46.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB47 : a≤47
              · exact FastProof195_47.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof195_48.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
  · by_cases HB72 : a≤72
    · by_cases HB60 : a≤60
      · by_cases HB54 : a≤54
        · by_cases HB51 : a≤51
          · by_cases HB49 : a≤49
            · exact FastProof195_49.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB50 : a≤50
              · exact FastProof195_50.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof195_51.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB52 : a≤52
            · exact FastProof195_52.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB53 : a≤53
              · exact FastProof195_53.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof195_54.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB57 : a≤57
          · by_cases HB55 : a≤55
            · exact FastProof195_55.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB56 : a≤56
              · exact FastProof195_56.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof195_57.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB58 : a≤58
            · exact FastProof195_58.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB59 : a≤59
              · exact FastProof195_59.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof195_60.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB66 : a≤66
        · by_cases HB63 : a≤63
          · by_cases HB61 : a≤61
            · exact FastProof195_61.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB62 : a≤62
              · exact FastProof195_62.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof195_63.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB64 : a≤64
            · exact FastProof195_64.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB65 : a≤65
              · exact FastProof195_65.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof195_66.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB69 : a≤69
          · by_cases HB67 : a≤67
            · exact FastProof195_67.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB68 : a≤68
              · exact FastProof195_68.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof195_69.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB70 : a≤70
            · exact FastProof195_70.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB71 : a≤71
              · exact FastProof195_71.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof195_72.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
    · by_cases HB84 : a≤84
      · by_cases HB78 : a≤78
        · by_cases HB75 : a≤75
          · by_cases HB73 : a≤73
            · exact FastProof195_73.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB74 : a≤74
              · exact FastProof195_74.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof195_75.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB76 : a≤76
            · exact FastProof195_76.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB77 : a≤77
              · exact FastProof195_77.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof195_78.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB81 : a≤81
          · by_cases HB79 : a≤79
            · exact FastProof195_79.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB80 : a≤80
              · exact FastProof195_80.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof195_81.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB82 : a≤82
            · exact FastProof195_82.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB83 : a≤83
              · exact FastProof195_83.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof195_84.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB90 : a≤90
        · by_cases HB87 : a≤87
          · by_cases HB85 : a≤85
            · exact FastProof195_85.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB86 : a≤86
              · exact FastProof195_86.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof195_87.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB88 : a≤88
            · exact FastProof195_88.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB89 : a≤89
              · exact FastProof195_89.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof195_90.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB93 : a≤93
          · by_cases HB91 : a≤91
            · exact FastProof195_91.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB92 : a≤92
              · exact FastProof195_92.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof195_93.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB94 : a≤94
            · exact FastProof195_94.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB95 : a≤95
              · exact FastProof195_95.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof195_96.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
end A359009.FastOrder195
