import FastProof183_1
import FastProof183_2
import FastProof183_3
import FastProof183_4
import FastProof183_5
import FastProof183_6
import FastProof183_7
import FastProof183_8
import FastProof183_9
import FastProof183_10
import FastProof183_11
import FastProof183_12
import FastProof183_13
import FastProof183_14
import FastProof183_15
import FastProof183_16
import FastProof183_17
import FastProof183_18
import FastProof183_19
import FastProof183_20
import FastProof183_21
import FastProof183_22
import FastProof183_23
import FastProof183_24
import FastProof183_25
import FastProof183_26
import FastProof183_27
import FastProof183_28
import FastProof183_29
import FastProof183_30
import FastProof183_31
import FastProof183_32
import FastProof183_33
import FastProof183_34
import FastProof183_35
import FastProof183_36
import FastProof183_37
import FastProof183_38
import FastProof183_39
import FastProof183_40
import FastProof183_41
import FastProof183_42
import FastProof183_43
import FastProof183_44
import FastProof183_45
import FastProof183_46
import FastProof183_47
import FastProof183_48
import FastProof183_49
import FastProof183_50
import FastProof183_51
import FastProof183_52
import FastProof183_53
import FastProof183_54
import FastProof183_55
import FastProof183_56
import FastProof183_57
import FastProof183_58
import FastProof183_59
import FastProof183_60
import FastProof183_61
import FastProof183_62
import FastProof183_63
import FastProof183_64
import FastProof183_65
import FastProof183_66
import FastProof183_67
import FastProof183_68
import FastProof183_69
import FastProof183_70
import FastProof183_71
import FastProof183_72
import FastProof183_73
import FastProof183_74
import FastProof183_75
import FastProof183_76
import FastProof183_77
import FastProof183_78
import FastProof183_79
import FastProof183_80
import FastProof183_81
import FastProof183_82
import FastProof183_83
import FastProof183_84
import FastProof183_85
import FastProof183_86
import FastProof183_87
import FastProof183_88
import FastProof183_89
import FastProof183_90

namespace A359009.FastOrder183
open Lean.Grind Std A401089 ComplexPair OrderedRing OrderedCircle SupportFourier
open PhasePowersReplay FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay Vertices183 FastTree183
set_option maxHeartbeats 2000000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem all_reduced (P : Int→R×R) (O : P 0=(1,0))
    (A : ∀ i j,P (i+j)=cmul (P i) (P j))
    (U : normSq (P 1).1 (P 1).2=1) (Z : (P 183).2=0)
    (H : ∀ i : Int,0<i→i<183→0<(P i).2)
    (a b c : Nat) (La : 0<a) (ab : a<b) (bc : b<c) (cn : c<183)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 183 a b) :
    special a b c=true∨CutOrSingle 183 (fun i=>asPoint (P (2*(i:Int)))) a b c := by
  have V := supports P O A U Z H
  unfold firstLabel at lc
  unfold pastLabel at uc
  have HA : a≤90 := by omega
  by_cases HB45 : a≤45
  · by_cases HB22 : a≤22
    · by_cases HB11 : a≤11
      · by_cases HB5 : a≤5
        · by_cases HB2 : a≤2
          · by_cases HB1 : a≤1
            · exact FastProof183_1.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof183_2.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB3 : a≤3
            · exact FastProof183_3.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB4 : a≤4
              · exact FastProof183_4.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof183_5.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB8 : a≤8
          · by_cases HB6 : a≤6
            · exact FastProof183_6.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB7 : a≤7
              · exact FastProof183_7.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof183_8.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB9 : a≤9
            · exact FastProof183_9.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB10 : a≤10
              · exact FastProof183_10.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof183_11.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB16 : a≤16
        · by_cases HB13 : a≤13
          · by_cases HB12 : a≤12
            · exact FastProof183_12.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof183_13.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB14 : a≤14
            · exact FastProof183_14.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB15 : a≤15
              · exact FastProof183_15.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof183_16.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB19 : a≤19
          · by_cases HB17 : a≤17
            · exact FastProof183_17.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB18 : a≤18
              · exact FastProof183_18.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof183_19.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB20 : a≤20
            · exact FastProof183_20.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB21 : a≤21
              · exact FastProof183_21.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof183_22.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
    · by_cases HB33 : a≤33
      · by_cases HB27 : a≤27
        · by_cases HB24 : a≤24
          · by_cases HB23 : a≤23
            · exact FastProof183_23.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof183_24.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB25 : a≤25
            · exact FastProof183_25.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB26 : a≤26
              · exact FastProof183_26.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof183_27.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB30 : a≤30
          · by_cases HB28 : a≤28
            · exact FastProof183_28.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB29 : a≤29
              · exact FastProof183_29.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof183_30.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB31 : a≤31
            · exact FastProof183_31.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB32 : a≤32
              · exact FastProof183_32.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof183_33.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB39 : a≤39
        · by_cases HB36 : a≤36
          · by_cases HB34 : a≤34
            · exact FastProof183_34.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB35 : a≤35
              · exact FastProof183_35.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof183_36.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB37 : a≤37
            · exact FastProof183_37.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB38 : a≤38
              · exact FastProof183_38.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof183_39.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB42 : a≤42
          · by_cases HB40 : a≤40
            · exact FastProof183_40.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB41 : a≤41
              · exact FastProof183_41.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof183_42.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB43 : a≤43
            · exact FastProof183_43.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB44 : a≤44
              · exact FastProof183_44.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof183_45.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
  · by_cases HB67 : a≤67
    · by_cases HB56 : a≤56
      · by_cases HB50 : a≤50
        · by_cases HB47 : a≤47
          · by_cases HB46 : a≤46
            · exact FastProof183_46.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof183_47.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB48 : a≤48
            · exact FastProof183_48.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB49 : a≤49
              · exact FastProof183_49.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof183_50.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB53 : a≤53
          · by_cases HB51 : a≤51
            · exact FastProof183_51.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB52 : a≤52
              · exact FastProof183_52.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof183_53.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB54 : a≤54
            · exact FastProof183_54.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB55 : a≤55
              · exact FastProof183_55.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof183_56.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB61 : a≤61
        · by_cases HB58 : a≤58
          · by_cases HB57 : a≤57
            · exact FastProof183_57.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof183_58.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB59 : a≤59
            · exact FastProof183_59.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB60 : a≤60
              · exact FastProof183_60.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof183_61.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB64 : a≤64
          · by_cases HB62 : a≤62
            · exact FastProof183_62.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB63 : a≤63
              · exact FastProof183_63.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof183_64.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB65 : a≤65
            · exact FastProof183_65.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB66 : a≤66
              · exact FastProof183_66.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof183_67.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
    · by_cases HB78 : a≤78
      · by_cases HB72 : a≤72
        · by_cases HB69 : a≤69
          · by_cases HB68 : a≤68
            · exact FastProof183_68.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof183_69.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB70 : a≤70
            · exact FastProof183_70.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB71 : a≤71
              · exact FastProof183_71.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof183_72.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB75 : a≤75
          · by_cases HB73 : a≤73
            · exact FastProof183_73.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB74 : a≤74
              · exact FastProof183_74.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof183_75.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB76 : a≤76
            · exact FastProof183_76.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB77 : a≤77
              · exact FastProof183_77.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof183_78.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB84 : a≤84
        · by_cases HB81 : a≤81
          · by_cases HB79 : a≤79
            · exact FastProof183_79.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB80 : a≤80
              · exact FastProof183_80.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof183_81.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB82 : a≤82
            · exact FastProof183_82.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB83 : a≤83
              · exact FastProof183_83.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof183_84.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB87 : a≤87
          · by_cases HB85 : a≤85
            · exact FastProof183_85.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB86 : a≤86
              · exact FastProof183_86.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof183_87.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB88 : a≤88
            · exact FastProof183_88.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB89 : a≤89
              · exact FastProof183_89.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof183_90.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
end A359009.FastOrder183
