import FastProof185_1
import FastProof185_2
import FastProof185_3
import FastProof185_4
import FastProof185_5
import FastProof185_6
import FastProof185_7
import FastProof185_8
import FastProof185_9
import FastProof185_10
import FastProof185_11
import FastProof185_12
import FastProof185_13
import FastProof185_14
import FastProof185_15
import FastProof185_16
import FastProof185_17
import FastProof185_18
import FastProof185_19
import FastProof185_20
import FastProof185_21
import FastProof185_22
import FastProof185_23
import FastProof185_24
import FastProof185_25
import FastProof185_26
import FastProof185_27
import FastProof185_28
import FastProof185_29
import FastProof185_30
import FastProof185_31
import FastProof185_32
import FastProof185_33
import FastProof185_34
import FastProof185_35
import FastProof185_36
import FastProof185_37
import FastProof185_38
import FastProof185_39
import FastProof185_40
import FastProof185_41
import FastProof185_42
import FastProof185_43
import FastProof185_44
import FastProof185_45
import FastProof185_46
import FastProof185_47
import FastProof185_48
import FastProof185_49
import FastProof185_50
import FastProof185_51
import FastProof185_52
import FastProof185_53
import FastProof185_54
import FastProof185_55
import FastProof185_56
import FastProof185_57
import FastProof185_58
import FastProof185_59
import FastProof185_60
import FastProof185_61
import FastProof185_62
import FastProof185_63
import FastProof185_64
import FastProof185_65
import FastProof185_66
import FastProof185_67
import FastProof185_68
import FastProof185_69
import FastProof185_70
import FastProof185_71
import FastProof185_72
import FastProof185_73
import FastProof185_74
import FastProof185_75
import FastProof185_76
import FastProof185_77
import FastProof185_78
import FastProof185_79
import FastProof185_80
import FastProof185_81
import FastProof185_82
import FastProof185_83
import FastProof185_84
import FastProof185_85
import FastProof185_86
import FastProof185_87
import FastProof185_88
import FastProof185_89
import FastProof185_90
import FastProof185_91

namespace A359009.FastOrder185
open Lean.Grind Std A401089 ComplexPair OrderedRing OrderedCircle SupportFourier
open PhasePowersReplay FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay Vertices185 FastTree185
set_option maxHeartbeats 2000000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem all_reduced (P : Int→R×R) (O : P 0=(1,0))
    (A : ∀ i j,P (i+j)=cmul (P i) (P j))
    (U : normSq (P 1).1 (P 1).2=1) (Z : (P 185).2=0)
    (H : ∀ i : Int,0<i→i<185→0<(P i).2)
    (a b c : Nat) (La : 0<a) (ab : a<b) (bc : b<c) (cn : c<185)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 185 a b) :
    special a b c=true∨CutOrSingle 185 (fun i=>asPoint (P (2*(i:Int)))) a b c := by
  have V := supports P O A U Z H
  unfold firstLabel at lc
  unfold pastLabel at uc
  have HA : a≤91 := by omega
  by_cases HB45 : a≤45
  · by_cases HB22 : a≤22
    · by_cases HB11 : a≤11
      · by_cases HB5 : a≤5
        · by_cases HB2 : a≤2
          · by_cases HB1 : a≤1
            · exact FastProof185_1.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof185_2.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB3 : a≤3
            · exact FastProof185_3.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB4 : a≤4
              · exact FastProof185_4.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof185_5.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB8 : a≤8
          · by_cases HB6 : a≤6
            · exact FastProof185_6.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB7 : a≤7
              · exact FastProof185_7.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof185_8.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB9 : a≤9
            · exact FastProof185_9.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB10 : a≤10
              · exact FastProof185_10.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof185_11.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB16 : a≤16
        · by_cases HB13 : a≤13
          · by_cases HB12 : a≤12
            · exact FastProof185_12.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof185_13.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB14 : a≤14
            · exact FastProof185_14.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB15 : a≤15
              · exact FastProof185_15.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof185_16.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB19 : a≤19
          · by_cases HB17 : a≤17
            · exact FastProof185_17.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB18 : a≤18
              · exact FastProof185_18.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof185_19.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB20 : a≤20
            · exact FastProof185_20.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB21 : a≤21
              · exact FastProof185_21.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof185_22.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
    · by_cases HB33 : a≤33
      · by_cases HB27 : a≤27
        · by_cases HB24 : a≤24
          · by_cases HB23 : a≤23
            · exact FastProof185_23.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof185_24.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB25 : a≤25
            · exact FastProof185_25.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB26 : a≤26
              · exact FastProof185_26.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof185_27.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB30 : a≤30
          · by_cases HB28 : a≤28
            · exact FastProof185_28.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB29 : a≤29
              · exact FastProof185_29.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof185_30.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB31 : a≤31
            · exact FastProof185_31.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB32 : a≤32
              · exact FastProof185_32.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof185_33.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB39 : a≤39
        · by_cases HB36 : a≤36
          · by_cases HB34 : a≤34
            · exact FastProof185_34.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB35 : a≤35
              · exact FastProof185_35.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof185_36.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB37 : a≤37
            · exact FastProof185_37.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB38 : a≤38
              · exact FastProof185_38.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof185_39.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB42 : a≤42
          · by_cases HB40 : a≤40
            · exact FastProof185_40.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB41 : a≤41
              · exact FastProof185_41.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof185_42.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB43 : a≤43
            · exact FastProof185_43.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB44 : a≤44
              · exact FastProof185_44.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof185_45.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
  · by_cases HB68 : a≤68
    · by_cases HB56 : a≤56
      · by_cases HB50 : a≤50
        · by_cases HB47 : a≤47
          · by_cases HB46 : a≤46
            · exact FastProof185_46.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof185_47.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB48 : a≤48
            · exact FastProof185_48.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB49 : a≤49
              · exact FastProof185_49.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof185_50.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB53 : a≤53
          · by_cases HB51 : a≤51
            · exact FastProof185_51.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB52 : a≤52
              · exact FastProof185_52.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof185_53.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB54 : a≤54
            · exact FastProof185_54.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB55 : a≤55
              · exact FastProof185_55.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof185_56.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB62 : a≤62
        · by_cases HB59 : a≤59
          · by_cases HB57 : a≤57
            · exact FastProof185_57.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB58 : a≤58
              · exact FastProof185_58.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof185_59.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB60 : a≤60
            · exact FastProof185_60.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB61 : a≤61
              · exact FastProof185_61.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof185_62.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB65 : a≤65
          · by_cases HB63 : a≤63
            · exact FastProof185_63.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB64 : a≤64
              · exact FastProof185_64.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof185_65.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB66 : a≤66
            · exact FastProof185_66.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB67 : a≤67
              · exact FastProof185_67.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof185_68.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
    · by_cases HB79 : a≤79
      · by_cases HB73 : a≤73
        · by_cases HB70 : a≤70
          · by_cases HB69 : a≤69
            · exact FastProof185_69.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof185_70.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB71 : a≤71
            · exact FastProof185_71.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB72 : a≤72
              · exact FastProof185_72.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof185_73.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB76 : a≤76
          · by_cases HB74 : a≤74
            · exact FastProof185_74.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB75 : a≤75
              · exact FastProof185_75.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof185_76.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB77 : a≤77
            · exact FastProof185_77.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB78 : a≤78
              · exact FastProof185_78.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof185_79.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB85 : a≤85
        · by_cases HB82 : a≤82
          · by_cases HB80 : a≤80
            · exact FastProof185_80.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB81 : a≤81
              · exact FastProof185_81.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof185_82.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB83 : a≤83
            · exact FastProof185_83.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB84 : a≤84
              · exact FastProof185_84.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof185_85.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB88 : a≤88
          · by_cases HB86 : a≤86
            · exact FastProof185_86.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB87 : a≤87
              · exact FastProof185_87.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof185_88.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB89 : a≤89
            · exact FastProof185_89.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB90 : a≤90
              · exact FastProof185_90.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof185_91.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
end A359009.FastOrder185
