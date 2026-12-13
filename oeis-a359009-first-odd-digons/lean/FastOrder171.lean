import FastProof171_1
import FastProof171_2
import FastProof171_3
import FastProof171_4
import FastProof171_5
import FastProof171_6
import FastProof171_7
import FastProof171_8
import FastProof171_9
import FastProof171_10
import FastProof171_11
import FastProof171_12
import FastProof171_13
import FastProof171_14
import FastProof171_15
import FastProof171_16
import FastProof171_17
import FastProof171_18
import FastProof171_19
import FastProof171_20
import FastProof171_21
import FastProof171_22
import FastProof171_23
import FastProof171_24
import FastProof171_25
import FastProof171_26
import FastProof171_27
import FastProof171_28
import FastProof171_29
import FastProof171_30
import FastProof171_31
import FastProof171_32
import FastProof171_33
import FastProof171_34
import FastProof171_35
import FastProof171_36
import FastProof171_37
import FastProof171_38
import FastProof171_39
import FastProof171_40
import FastProof171_41
import FastProof171_42
import FastProof171_43
import FastProof171_44
import FastProof171_45
import FastProof171_46
import FastProof171_47
import FastProof171_48
import FastProof171_49
import FastProof171_50
import FastProof171_51
import FastProof171_52
import FastProof171_53
import FastProof171_54
import FastProof171_55
import FastProof171_56
import FastProof171_57
import FastProof171_58
import FastProof171_59
import FastProof171_60
import FastProof171_61
import FastProof171_62
import FastProof171_63
import FastProof171_64
import FastProof171_65
import FastProof171_66
import FastProof171_67
import FastProof171_68
import FastProof171_69
import FastProof171_70
import FastProof171_71
import FastProof171_72
import FastProof171_73
import FastProof171_74
import FastProof171_75
import FastProof171_76
import FastProof171_77
import FastProof171_78
import FastProof171_79
import FastProof171_80
import FastProof171_81
import FastProof171_82
import FastProof171_83
import FastProof171_84

namespace A359009.FastOrder171
open Lean.Grind Std A401089 ComplexPair OrderedRing OrderedCircle SupportFourier
open PhasePowersReplay FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay Vertices171 FastTree171
set_option maxHeartbeats 2000000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem all_reduced (P : Int→R×R) (O : P 0=(1,0))
    (A : ∀ i j,P (i+j)=cmul (P i) (P j))
    (U : normSq (P 1).1 (P 1).2=1) (Z : (P 171).2=0)
    (H : ∀ i : Int,0<i→i<171→0<(P i).2)
    (a b c : Nat) (La : 0<a) (ab : a<b) (bc : b<c) (cn : c<171)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 171 a b) :
    special a b c=true∨CutOrSingle 171 (fun i=>asPoint (P (2*(i:Int)))) a b c := by
  have V := supports P O A U Z H
  unfold firstLabel at lc
  unfold pastLabel at uc
  have HA : a≤84 := by omega
  by_cases HB42 : a≤42
  · by_cases HB21 : a≤21
    · by_cases HB10 : a≤10
      · by_cases HB5 : a≤5
        · by_cases HB2 : a≤2
          · by_cases HB1 : a≤1
            · exact FastProof171_1.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof171_2.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB3 : a≤3
            · exact FastProof171_3.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB4 : a≤4
              · exact FastProof171_4.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof171_5.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB7 : a≤7
          · by_cases HB6 : a≤6
            · exact FastProof171_6.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof171_7.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB8 : a≤8
            · exact FastProof171_8.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB9 : a≤9
              · exact FastProof171_9.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof171_10.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB15 : a≤15
        · by_cases HB12 : a≤12
          · by_cases HB11 : a≤11
            · exact FastProof171_11.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof171_12.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB13 : a≤13
            · exact FastProof171_13.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB14 : a≤14
              · exact FastProof171_14.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof171_15.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB18 : a≤18
          · by_cases HB16 : a≤16
            · exact FastProof171_16.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB17 : a≤17
              · exact FastProof171_17.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof171_18.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB19 : a≤19
            · exact FastProof171_19.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB20 : a≤20
              · exact FastProof171_20.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof171_21.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
    · by_cases HB31 : a≤31
      · by_cases HB26 : a≤26
        · by_cases HB23 : a≤23
          · by_cases HB22 : a≤22
            · exact FastProof171_22.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof171_23.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB24 : a≤24
            · exact FastProof171_24.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB25 : a≤25
              · exact FastProof171_25.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof171_26.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB28 : a≤28
          · by_cases HB27 : a≤27
            · exact FastProof171_27.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof171_28.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB29 : a≤29
            · exact FastProof171_29.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB30 : a≤30
              · exact FastProof171_30.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof171_31.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB36 : a≤36
        · by_cases HB33 : a≤33
          · by_cases HB32 : a≤32
            · exact FastProof171_32.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof171_33.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB34 : a≤34
            · exact FastProof171_34.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB35 : a≤35
              · exact FastProof171_35.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof171_36.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB39 : a≤39
          · by_cases HB37 : a≤37
            · exact FastProof171_37.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB38 : a≤38
              · exact FastProof171_38.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof171_39.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB40 : a≤40
            · exact FastProof171_40.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB41 : a≤41
              · exact FastProof171_41.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof171_42.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
  · by_cases HB63 : a≤63
    · by_cases HB52 : a≤52
      · by_cases HB47 : a≤47
        · by_cases HB44 : a≤44
          · by_cases HB43 : a≤43
            · exact FastProof171_43.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof171_44.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB45 : a≤45
            · exact FastProof171_45.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB46 : a≤46
              · exact FastProof171_46.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof171_47.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB49 : a≤49
          · by_cases HB48 : a≤48
            · exact FastProof171_48.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof171_49.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB50 : a≤50
            · exact FastProof171_50.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB51 : a≤51
              · exact FastProof171_51.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof171_52.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB57 : a≤57
        · by_cases HB54 : a≤54
          · by_cases HB53 : a≤53
            · exact FastProof171_53.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof171_54.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB55 : a≤55
            · exact FastProof171_55.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB56 : a≤56
              · exact FastProof171_56.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof171_57.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB60 : a≤60
          · by_cases HB58 : a≤58
            · exact FastProof171_58.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB59 : a≤59
              · exact FastProof171_59.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof171_60.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB61 : a≤61
            · exact FastProof171_61.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB62 : a≤62
              · exact FastProof171_62.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof171_63.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
    · by_cases HB73 : a≤73
      · by_cases HB68 : a≤68
        · by_cases HB65 : a≤65
          · by_cases HB64 : a≤64
            · exact FastProof171_64.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof171_65.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB66 : a≤66
            · exact FastProof171_66.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB67 : a≤67
              · exact FastProof171_67.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof171_68.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB70 : a≤70
          · by_cases HB69 : a≤69
            · exact FastProof171_69.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof171_70.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB71 : a≤71
            · exact FastProof171_71.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB72 : a≤72
              · exact FastProof171_72.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof171_73.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB78 : a≤78
        · by_cases HB75 : a≤75
          · by_cases HB74 : a≤74
            · exact FastProof171_74.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof171_75.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB76 : a≤76
            · exact FastProof171_76.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB77 : a≤77
              · exact FastProof171_77.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof171_78.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB81 : a≤81
          · by_cases HB79 : a≤79
            · exact FastProof171_79.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB80 : a≤80
              · exact FastProof171_80.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof171_81.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB82 : a≤82
            · exact FastProof171_82.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB83 : a≤83
              · exact FastProof171_83.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof171_84.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
end A359009.FastOrder171
