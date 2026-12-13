import FastProof175_1
import FastProof175_2
import FastProof175_3
import FastProof175_4
import FastProof175_5
import FastProof175_6
import FastProof175_7
import FastProof175_8
import FastProof175_9
import FastProof175_10
import FastProof175_11
import FastProof175_12
import FastProof175_13
import FastProof175_14
import FastProof175_15
import FastProof175_16
import FastProof175_17
import FastProof175_18
import FastProof175_19
import FastProof175_20
import FastProof175_21
import FastProof175_22
import FastProof175_23
import FastProof175_24
import FastProof175_25
import FastProof175_26
import FastProof175_27
import FastProof175_28
import FastProof175_29
import FastProof175_30
import FastProof175_31
import FastProof175_32
import FastProof175_33
import FastProof175_34
import FastProof175_35
import FastProof175_36
import FastProof175_37
import FastProof175_38
import FastProof175_39
import FastProof175_40
import FastProof175_41
import FastProof175_42
import FastProof175_43
import FastProof175_44
import FastProof175_45
import FastProof175_46
import FastProof175_47
import FastProof175_48
import FastProof175_49
import FastProof175_50
import FastProof175_51
import FastProof175_52
import FastProof175_53
import FastProof175_54
import FastProof175_55
import FastProof175_56
import FastProof175_57
import FastProof175_58
import FastProof175_59
import FastProof175_60
import FastProof175_61
import FastProof175_62
import FastProof175_63
import FastProof175_64
import FastProof175_65
import FastProof175_66
import FastProof175_67
import FastProof175_68
import FastProof175_69
import FastProof175_70
import FastProof175_71
import FastProof175_72
import FastProof175_73
import FastProof175_74
import FastProof175_75
import FastProof175_76
import FastProof175_77
import FastProof175_78
import FastProof175_79
import FastProof175_80
import FastProof175_81
import FastProof175_82
import FastProof175_83
import FastProof175_84
import FastProof175_85
import FastProof175_86

namespace A359009.FastOrder175
open Lean.Grind Std A401089 ComplexPair OrderedRing OrderedCircle SupportFourier
open PhasePowersReplay FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay Vertices175 FastTree175
set_option maxHeartbeats 2000000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem all_reduced (P : Int→R×R) (O : P 0=(1,0))
    (A : ∀ i j,P (i+j)=cmul (P i) (P j))
    (U : normSq (P 1).1 (P 1).2=1) (Z : (P 175).2=0)
    (H : ∀ i : Int,0<i→i<175→0<(P i).2)
    (a b c : Nat) (La : 0<a) (ab : a<b) (bc : b<c) (cn : c<175)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 175 a b) :
    special a b c=true∨CutOrSingle 175 (fun i=>asPoint (P (2*(i:Int)))) a b c := by
  have V := supports P O A U Z H
  unfold firstLabel at lc
  unfold pastLabel at uc
  have HA : a≤86 := by omega
  by_cases HB43 : a≤43
  · by_cases HB21 : a≤21
    · by_cases HB10 : a≤10
      · by_cases HB5 : a≤5
        · by_cases HB2 : a≤2
          · by_cases HB1 : a≤1
            · exact FastProof175_1.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof175_2.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB3 : a≤3
            · exact FastProof175_3.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB4 : a≤4
              · exact FastProof175_4.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof175_5.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB7 : a≤7
          · by_cases HB6 : a≤6
            · exact FastProof175_6.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof175_7.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB8 : a≤8
            · exact FastProof175_8.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB9 : a≤9
              · exact FastProof175_9.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof175_10.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB15 : a≤15
        · by_cases HB12 : a≤12
          · by_cases HB11 : a≤11
            · exact FastProof175_11.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof175_12.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB13 : a≤13
            · exact FastProof175_13.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB14 : a≤14
              · exact FastProof175_14.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof175_15.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB18 : a≤18
          · by_cases HB16 : a≤16
            · exact FastProof175_16.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB17 : a≤17
              · exact FastProof175_17.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof175_18.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB19 : a≤19
            · exact FastProof175_19.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB20 : a≤20
              · exact FastProof175_20.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof175_21.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
    · by_cases HB32 : a≤32
      · by_cases HB26 : a≤26
        · by_cases HB23 : a≤23
          · by_cases HB22 : a≤22
            · exact FastProof175_22.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof175_23.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB24 : a≤24
            · exact FastProof175_24.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB25 : a≤25
              · exact FastProof175_25.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof175_26.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB29 : a≤29
          · by_cases HB27 : a≤27
            · exact FastProof175_27.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB28 : a≤28
              · exact FastProof175_28.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof175_29.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB30 : a≤30
            · exact FastProof175_30.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB31 : a≤31
              · exact FastProof175_31.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof175_32.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB37 : a≤37
        · by_cases HB34 : a≤34
          · by_cases HB33 : a≤33
            · exact FastProof175_33.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof175_34.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB35 : a≤35
            · exact FastProof175_35.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB36 : a≤36
              · exact FastProof175_36.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof175_37.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB40 : a≤40
          · by_cases HB38 : a≤38
            · exact FastProof175_38.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB39 : a≤39
              · exact FastProof175_39.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof175_40.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB41 : a≤41
            · exact FastProof175_41.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB42 : a≤42
              · exact FastProof175_42.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof175_43.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
  · by_cases HB64 : a≤64
    · by_cases HB53 : a≤53
      · by_cases HB48 : a≤48
        · by_cases HB45 : a≤45
          · by_cases HB44 : a≤44
            · exact FastProof175_44.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof175_45.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB46 : a≤46
            · exact FastProof175_46.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB47 : a≤47
              · exact FastProof175_47.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof175_48.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB50 : a≤50
          · by_cases HB49 : a≤49
            · exact FastProof175_49.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof175_50.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB51 : a≤51
            · exact FastProof175_51.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB52 : a≤52
              · exact FastProof175_52.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof175_53.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB58 : a≤58
        · by_cases HB55 : a≤55
          · by_cases HB54 : a≤54
            · exact FastProof175_54.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof175_55.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB56 : a≤56
            · exact FastProof175_56.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB57 : a≤57
              · exact FastProof175_57.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof175_58.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB61 : a≤61
          · by_cases HB59 : a≤59
            · exact FastProof175_59.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB60 : a≤60
              · exact FastProof175_60.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof175_61.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB62 : a≤62
            · exact FastProof175_62.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB63 : a≤63
              · exact FastProof175_63.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof175_64.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
    · by_cases HB75 : a≤75
      · by_cases HB69 : a≤69
        · by_cases HB66 : a≤66
          · by_cases HB65 : a≤65
            · exact FastProof175_65.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof175_66.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB67 : a≤67
            · exact FastProof175_67.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB68 : a≤68
              · exact FastProof175_68.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof175_69.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB72 : a≤72
          · by_cases HB70 : a≤70
            · exact FastProof175_70.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB71 : a≤71
              · exact FastProof175_71.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof175_72.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB73 : a≤73
            · exact FastProof175_73.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB74 : a≤74
              · exact FastProof175_74.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof175_75.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB80 : a≤80
        · by_cases HB77 : a≤77
          · by_cases HB76 : a≤76
            · exact FastProof175_76.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof175_77.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB78 : a≤78
            · exact FastProof175_78.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB79 : a≤79
              · exact FastProof175_79.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof175_80.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB83 : a≤83
          · by_cases HB81 : a≤81
            · exact FastProof175_81.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB82 : a≤82
              · exact FastProof175_82.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof175_83.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB84 : a≤84
            · exact FastProof175_84.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB85 : a≤85
              · exact FastProof175_85.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof175_86.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
end A359009.FastOrder175
