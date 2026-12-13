import FastProof169_1
import FastProof169_2
import FastProof169_3
import FastProof169_4
import FastProof169_5
import FastProof169_6
import FastProof169_7
import FastProof169_8
import FastProof169_9
import FastProof169_10
import FastProof169_11
import FastProof169_12
import FastProof169_13
import FastProof169_14
import FastProof169_15
import FastProof169_16
import FastProof169_17
import FastProof169_18
import FastProof169_19
import FastProof169_20
import FastProof169_21
import FastProof169_22
import FastProof169_23
import FastProof169_24
import FastProof169_25
import FastProof169_26
import FastProof169_27
import FastProof169_28
import FastProof169_29
import FastProof169_30
import FastProof169_31
import FastProof169_32
import FastProof169_33
import FastProof169_34
import FastProof169_35
import FastProof169_36
import FastProof169_37
import FastProof169_38
import FastProof169_39
import FastProof169_40
import FastProof169_41
import FastProof169_42
import FastProof169_43
import FastProof169_44
import FastProof169_45
import FastProof169_46
import FastProof169_47
import FastProof169_48
import FastProof169_49
import FastProof169_50
import FastProof169_51
import FastProof169_52
import FastProof169_53
import FastProof169_54
import FastProof169_55
import FastProof169_56
import FastProof169_57
import FastProof169_58
import FastProof169_59
import FastProof169_60
import FastProof169_61
import FastProof169_62
import FastProof169_63
import FastProof169_64
import FastProof169_65
import FastProof169_66
import FastProof169_67
import FastProof169_68
import FastProof169_69
import FastProof169_70
import FastProof169_71
import FastProof169_72
import FastProof169_73
import FastProof169_74
import FastProof169_75
import FastProof169_76
import FastProof169_77
import FastProof169_78
import FastProof169_79
import FastProof169_80
import FastProof169_81
import FastProof169_82
import FastProof169_83

namespace A359009.FastOrder169
open Lean.Grind Std A401089 ComplexPair OrderedRing OrderedCircle SupportFourier
open PhasePowersReplay FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay Vertices169 FastTree169
set_option maxHeartbeats 2000000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem all_reduced (P : Int→R×R) (O : P 0=(1,0))
    (A : ∀ i j,P (i+j)=cmul (P i) (P j))
    (U : normSq (P 1).1 (P 1).2=1) (Z : (P 169).2=0)
    (H : ∀ i : Int,0<i→i<169→0<(P i).2)
    (a b c : Nat) (La : 0<a) (ab : a<b) (bc : b<c) (cn : c<169)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 169 a b) :
    special a b c=true∨CutOrSingle 169 (fun i=>asPoint (P (2*(i:Int)))) a b c := by
  have V := supports P O A U Z H
  unfold firstLabel at lc
  unfold pastLabel at uc
  have HA : a≤83 := by omega
  by_cases HB41 : a≤41
  · by_cases HB20 : a≤20
    · by_cases HB10 : a≤10
      · by_cases HB5 : a≤5
        · by_cases HB2 : a≤2
          · by_cases HB1 : a≤1
            · exact FastProof169_1.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof169_2.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB3 : a≤3
            · exact FastProof169_3.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB4 : a≤4
              · exact FastProof169_4.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof169_5.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB7 : a≤7
          · by_cases HB6 : a≤6
            · exact FastProof169_6.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof169_7.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB8 : a≤8
            · exact FastProof169_8.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB9 : a≤9
              · exact FastProof169_9.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof169_10.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB15 : a≤15
        · by_cases HB12 : a≤12
          · by_cases HB11 : a≤11
            · exact FastProof169_11.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof169_12.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB13 : a≤13
            · exact FastProof169_13.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB14 : a≤14
              · exact FastProof169_14.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof169_15.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB17 : a≤17
          · by_cases HB16 : a≤16
            · exact FastProof169_16.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof169_17.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB18 : a≤18
            · exact FastProof169_18.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB19 : a≤19
              · exact FastProof169_19.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof169_20.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
    · by_cases HB30 : a≤30
      · by_cases HB25 : a≤25
        · by_cases HB22 : a≤22
          · by_cases HB21 : a≤21
            · exact FastProof169_21.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof169_22.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB23 : a≤23
            · exact FastProof169_23.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB24 : a≤24
              · exact FastProof169_24.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof169_25.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB27 : a≤27
          · by_cases HB26 : a≤26
            · exact FastProof169_26.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof169_27.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB28 : a≤28
            · exact FastProof169_28.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB29 : a≤29
              · exact FastProof169_29.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof169_30.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB35 : a≤35
        · by_cases HB32 : a≤32
          · by_cases HB31 : a≤31
            · exact FastProof169_31.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof169_32.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB33 : a≤33
            · exact FastProof169_33.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB34 : a≤34
              · exact FastProof169_34.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof169_35.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB38 : a≤38
          · by_cases HB36 : a≤36
            · exact FastProof169_36.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB37 : a≤37
              · exact FastProof169_37.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof169_38.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB39 : a≤39
            · exact FastProof169_39.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB40 : a≤40
              · exact FastProof169_40.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof169_41.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
  · by_cases HB62 : a≤62
    · by_cases HB51 : a≤51
      · by_cases HB46 : a≤46
        · by_cases HB43 : a≤43
          · by_cases HB42 : a≤42
            · exact FastProof169_42.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof169_43.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB44 : a≤44
            · exact FastProof169_44.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB45 : a≤45
              · exact FastProof169_45.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof169_46.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB48 : a≤48
          · by_cases HB47 : a≤47
            · exact FastProof169_47.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof169_48.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB49 : a≤49
            · exact FastProof169_49.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB50 : a≤50
              · exact FastProof169_50.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof169_51.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB56 : a≤56
        · by_cases HB53 : a≤53
          · by_cases HB52 : a≤52
            · exact FastProof169_52.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof169_53.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB54 : a≤54
            · exact FastProof169_54.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB55 : a≤55
              · exact FastProof169_55.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof169_56.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB59 : a≤59
          · by_cases HB57 : a≤57
            · exact FastProof169_57.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB58 : a≤58
              · exact FastProof169_58.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof169_59.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB60 : a≤60
            · exact FastProof169_60.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB61 : a≤61
              · exact FastProof169_61.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof169_62.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
    · by_cases HB72 : a≤72
      · by_cases HB67 : a≤67
        · by_cases HB64 : a≤64
          · by_cases HB63 : a≤63
            · exact FastProof169_63.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof169_64.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB65 : a≤65
            · exact FastProof169_65.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB66 : a≤66
              · exact FastProof169_66.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof169_67.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB69 : a≤69
          · by_cases HB68 : a≤68
            · exact FastProof169_68.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof169_69.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB70 : a≤70
            · exact FastProof169_70.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB71 : a≤71
              · exact FastProof169_71.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof169_72.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB77 : a≤77
        · by_cases HB74 : a≤74
          · by_cases HB73 : a≤73
            · exact FastProof169_73.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof169_74.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB75 : a≤75
            · exact FastProof169_75.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB76 : a≤76
              · exact FastProof169_76.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof169_77.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB80 : a≤80
          · by_cases HB78 : a≤78
            · exact FastProof169_78.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB79 : a≤79
              · exact FastProof169_79.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof169_80.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB81 : a≤81
            · exact FastProof169_81.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB82 : a≤82
              · exact FastProof169_82.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof169_83.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
end A359009.FastOrder169
