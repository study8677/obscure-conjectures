import FastProof181_1
import FastProof181_2
import FastProof181_3
import FastProof181_4
import FastProof181_5
import FastProof181_6
import FastProof181_7
import FastProof181_8
import FastProof181_9
import FastProof181_10
import FastProof181_11
import FastProof181_12
import FastProof181_13
import FastProof181_14
import FastProof181_15
import FastProof181_16
import FastProof181_17
import FastProof181_18
import FastProof181_19
import FastProof181_20
import FastProof181_21
import FastProof181_22
import FastProof181_23
import FastProof181_24
import FastProof181_25
import FastProof181_26
import FastProof181_27
import FastProof181_28
import FastProof181_29
import FastProof181_30
import FastProof181_31
import FastProof181_32
import FastProof181_33
import FastProof181_34
import FastProof181_35
import FastProof181_36
import FastProof181_37
import FastProof181_38
import FastProof181_39
import FastProof181_40
import FastProof181_41
import FastProof181_42
import FastProof181_43
import FastProof181_44
import FastProof181_45
import FastProof181_46
import FastProof181_47
import FastProof181_48
import FastProof181_49
import FastProof181_50
import FastProof181_51
import FastProof181_52
import FastProof181_53
import FastProof181_54
import FastProof181_55
import FastProof181_56
import FastProof181_57
import FastProof181_58
import FastProof181_59
import FastProof181_60
import FastProof181_61
import FastProof181_62
import FastProof181_63
import FastProof181_64
import FastProof181_65
import FastProof181_66
import FastProof181_67
import FastProof181_68
import FastProof181_69
import FastProof181_70
import FastProof181_71
import FastProof181_72
import FastProof181_73
import FastProof181_74
import FastProof181_75
import FastProof181_76
import FastProof181_77
import FastProof181_78
import FastProof181_79
import FastProof181_80
import FastProof181_81
import FastProof181_82
import FastProof181_83
import FastProof181_84
import FastProof181_85
import FastProof181_86
import FastProof181_87
import FastProof181_88
import FastProof181_89

namespace A359009.FastOrder181
open Lean.Grind Std A401089 ComplexPair OrderedRing OrderedCircle SupportFourier
open PhasePowersReplay FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay Vertices181 FastTree181
set_option maxHeartbeats 2000000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem all_reduced (P : Int→R×R) (O : P 0=(1,0))
    (A : ∀ i j,P (i+j)=cmul (P i) (P j))
    (U : normSq (P 1).1 (P 1).2=1) (Z : (P 181).2=0)
    (H : ∀ i : Int,0<i→i<181→0<(P i).2)
    (a b c : Nat) (La : 0<a) (ab : a<b) (bc : b<c) (cn : c<181)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 181 a b) :
    special a b c=true∨CutOrSingle 181 (fun i=>asPoint (P (2*(i:Int)))) a b c := by
  have V := supports P O A U Z H
  unfold firstLabel at lc
  unfold pastLabel at uc
  have HA : a≤89 := by omega
  by_cases HB44 : a≤44
  · by_cases HB22 : a≤22
    · by_cases HB11 : a≤11
      · by_cases HB5 : a≤5
        · by_cases HB2 : a≤2
          · by_cases HB1 : a≤1
            · exact FastProof181_1.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof181_2.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB3 : a≤3
            · exact FastProof181_3.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB4 : a≤4
              · exact FastProof181_4.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof181_5.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB8 : a≤8
          · by_cases HB6 : a≤6
            · exact FastProof181_6.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB7 : a≤7
              · exact FastProof181_7.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof181_8.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB9 : a≤9
            · exact FastProof181_9.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB10 : a≤10
              · exact FastProof181_10.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof181_11.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB16 : a≤16
        · by_cases HB13 : a≤13
          · by_cases HB12 : a≤12
            · exact FastProof181_12.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof181_13.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB14 : a≤14
            · exact FastProof181_14.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB15 : a≤15
              · exact FastProof181_15.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof181_16.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB19 : a≤19
          · by_cases HB17 : a≤17
            · exact FastProof181_17.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB18 : a≤18
              · exact FastProof181_18.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof181_19.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB20 : a≤20
            · exact FastProof181_20.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB21 : a≤21
              · exact FastProof181_21.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof181_22.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
    · by_cases HB33 : a≤33
      · by_cases HB27 : a≤27
        · by_cases HB24 : a≤24
          · by_cases HB23 : a≤23
            · exact FastProof181_23.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof181_24.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB25 : a≤25
            · exact FastProof181_25.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB26 : a≤26
              · exact FastProof181_26.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof181_27.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB30 : a≤30
          · by_cases HB28 : a≤28
            · exact FastProof181_28.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB29 : a≤29
              · exact FastProof181_29.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof181_30.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB31 : a≤31
            · exact FastProof181_31.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB32 : a≤32
              · exact FastProof181_32.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof181_33.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB38 : a≤38
        · by_cases HB35 : a≤35
          · by_cases HB34 : a≤34
            · exact FastProof181_34.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof181_35.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB36 : a≤36
            · exact FastProof181_36.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB37 : a≤37
              · exact FastProof181_37.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof181_38.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB41 : a≤41
          · by_cases HB39 : a≤39
            · exact FastProof181_39.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB40 : a≤40
              · exact FastProof181_40.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof181_41.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB42 : a≤42
            · exact FastProof181_42.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB43 : a≤43
              · exact FastProof181_43.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof181_44.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
  · by_cases HB66 : a≤66
    · by_cases HB55 : a≤55
      · by_cases HB49 : a≤49
        · by_cases HB46 : a≤46
          · by_cases HB45 : a≤45
            · exact FastProof181_45.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof181_46.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB47 : a≤47
            · exact FastProof181_47.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB48 : a≤48
              · exact FastProof181_48.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof181_49.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB52 : a≤52
          · by_cases HB50 : a≤50
            · exact FastProof181_50.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB51 : a≤51
              · exact FastProof181_51.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof181_52.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB53 : a≤53
            · exact FastProof181_53.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB54 : a≤54
              · exact FastProof181_54.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof181_55.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB60 : a≤60
        · by_cases HB57 : a≤57
          · by_cases HB56 : a≤56
            · exact FastProof181_56.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof181_57.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB58 : a≤58
            · exact FastProof181_58.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB59 : a≤59
              · exact FastProof181_59.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof181_60.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB63 : a≤63
          · by_cases HB61 : a≤61
            · exact FastProof181_61.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB62 : a≤62
              · exact FastProof181_62.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof181_63.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB64 : a≤64
            · exact FastProof181_64.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB65 : a≤65
              · exact FastProof181_65.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof181_66.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
    · by_cases HB77 : a≤77
      · by_cases HB71 : a≤71
        · by_cases HB68 : a≤68
          · by_cases HB67 : a≤67
            · exact FastProof181_67.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof181_68.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB69 : a≤69
            · exact FastProof181_69.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB70 : a≤70
              · exact FastProof181_70.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof181_71.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB74 : a≤74
          · by_cases HB72 : a≤72
            · exact FastProof181_72.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB73 : a≤73
              · exact FastProof181_73.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof181_74.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB75 : a≤75
            · exact FastProof181_75.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB76 : a≤76
              · exact FastProof181_76.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof181_77.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB83 : a≤83
        · by_cases HB80 : a≤80
          · by_cases HB78 : a≤78
            · exact FastProof181_78.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB79 : a≤79
              · exact FastProof181_79.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof181_80.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB81 : a≤81
            · exact FastProof181_81.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB82 : a≤82
              · exact FastProof181_82.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof181_83.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB86 : a≤86
          · by_cases HB84 : a≤84
            · exact FastProof181_84.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB85 : a≤85
              · exact FastProof181_85.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof181_86.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB87 : a≤87
            · exact FastProof181_87.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB88 : a≤88
              · exact FastProof181_88.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof181_89.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
end A359009.FastOrder181
