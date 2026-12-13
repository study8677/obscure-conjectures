import FastProof161_1
import FastProof161_2
import FastProof161_3
import FastProof161_4
import FastProof161_5
import FastProof161_6
import FastProof161_7
import FastProof161_8
import FastProof161_9
import FastProof161_10
import FastProof161_11
import FastProof161_12
import FastProof161_13
import FastProof161_14
import FastProof161_15
import FastProof161_16
import FastProof161_17
import FastProof161_18
import FastProof161_19
import FastProof161_20
import FastProof161_21
import FastProof161_22
import FastProof161_23
import FastProof161_24
import FastProof161_25
import FastProof161_26
import FastProof161_27
import FastProof161_28
import FastProof161_29
import FastProof161_30
import FastProof161_31
import FastProof161_32
import FastProof161_33
import FastProof161_34
import FastProof161_35
import FastProof161_36
import FastProof161_37
import FastProof161_38
import FastProof161_39
import FastProof161_40
import FastProof161_41
import FastProof161_42
import FastProof161_43
import FastProof161_44
import FastProof161_45
import FastProof161_46
import FastProof161_47
import FastProof161_48
import FastProof161_49
import FastProof161_50
import FastProof161_51
import FastProof161_52
import FastProof161_53
import FastProof161_54
import FastProof161_55
import FastProof161_56
import FastProof161_57
import FastProof161_58
import FastProof161_59
import FastProof161_60
import FastProof161_61
import FastProof161_62
import FastProof161_63
import FastProof161_64
import FastProof161_65
import FastProof161_66
import FastProof161_67
import FastProof161_68
import FastProof161_69
import FastProof161_70
import FastProof161_71
import FastProof161_72
import FastProof161_73
import FastProof161_74
import FastProof161_75
import FastProof161_76
import FastProof161_77
import FastProof161_78
import FastProof161_79

namespace A359009.FastOrder161
open Lean.Grind Std A401089 ComplexPair OrderedRing OrderedCircle SupportFourier
open PhasePowersReplay FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay Vertices161 FastTree161
set_option maxHeartbeats 2000000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem all_reduced (P : Int→R×R) (O : P 0=(1,0))
    (A : ∀ i j,P (i+j)=cmul (P i) (P j))
    (U : normSq (P 1).1 (P 1).2=1) (Z : (P 161).2=0)
    (H : ∀ i : Int,0<i→i<161→0<(P i).2)
    (a b c : Nat) (La : 0<a) (ab : a<b) (bc : b<c) (cn : c<161)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 161 a b) :
    special a b c=true∨CutOrSingle 161 (fun i=>asPoint (P (2*(i:Int)))) a b c := by
  have V := supports P O A U Z H
  unfold firstLabel at lc
  unfold pastLabel at uc
  have HA : a≤79 := by omega
  by_cases HB39 : a≤39
  · by_cases HB19 : a≤19
    · by_cases HB9 : a≤9
      · by_cases HB4 : a≤4
        · by_cases HB2 : a≤2
          · by_cases HB1 : a≤1
            · exact FastProof161_1.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof161_2.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB3 : a≤3
            · exact FastProof161_3.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof161_4.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB6 : a≤6
          · by_cases HB5 : a≤5
            · exact FastProof161_5.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof161_6.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB7 : a≤7
            · exact FastProof161_7.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB8 : a≤8
              · exact FastProof161_8.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof161_9.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB14 : a≤14
        · by_cases HB11 : a≤11
          · by_cases HB10 : a≤10
            · exact FastProof161_10.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof161_11.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB12 : a≤12
            · exact FastProof161_12.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB13 : a≤13
              · exact FastProof161_13.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof161_14.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB16 : a≤16
          · by_cases HB15 : a≤15
            · exact FastProof161_15.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof161_16.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB17 : a≤17
            · exact FastProof161_17.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB18 : a≤18
              · exact FastProof161_18.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof161_19.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
    · by_cases HB29 : a≤29
      · by_cases HB24 : a≤24
        · by_cases HB21 : a≤21
          · by_cases HB20 : a≤20
            · exact FastProof161_20.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof161_21.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB22 : a≤22
            · exact FastProof161_22.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB23 : a≤23
              · exact FastProof161_23.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof161_24.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB26 : a≤26
          · by_cases HB25 : a≤25
            · exact FastProof161_25.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof161_26.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB27 : a≤27
            · exact FastProof161_27.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB28 : a≤28
              · exact FastProof161_28.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof161_29.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB34 : a≤34
        · by_cases HB31 : a≤31
          · by_cases HB30 : a≤30
            · exact FastProof161_30.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof161_31.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB32 : a≤32
            · exact FastProof161_32.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB33 : a≤33
              · exact FastProof161_33.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof161_34.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB36 : a≤36
          · by_cases HB35 : a≤35
            · exact FastProof161_35.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof161_36.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB37 : a≤37
            · exact FastProof161_37.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB38 : a≤38
              · exact FastProof161_38.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof161_39.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
  · by_cases HB59 : a≤59
    · by_cases HB49 : a≤49
      · by_cases HB44 : a≤44
        · by_cases HB41 : a≤41
          · by_cases HB40 : a≤40
            · exact FastProof161_40.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof161_41.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB42 : a≤42
            · exact FastProof161_42.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB43 : a≤43
              · exact FastProof161_43.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof161_44.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB46 : a≤46
          · by_cases HB45 : a≤45
            · exact FastProof161_45.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof161_46.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB47 : a≤47
            · exact FastProof161_47.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB48 : a≤48
              · exact FastProof161_48.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof161_49.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB54 : a≤54
        · by_cases HB51 : a≤51
          · by_cases HB50 : a≤50
            · exact FastProof161_50.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof161_51.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB52 : a≤52
            · exact FastProof161_52.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB53 : a≤53
              · exact FastProof161_53.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof161_54.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB56 : a≤56
          · by_cases HB55 : a≤55
            · exact FastProof161_55.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof161_56.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB57 : a≤57
            · exact FastProof161_57.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB58 : a≤58
              · exact FastProof161_58.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof161_59.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
    · by_cases HB69 : a≤69
      · by_cases HB64 : a≤64
        · by_cases HB61 : a≤61
          · by_cases HB60 : a≤60
            · exact FastProof161_60.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof161_61.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB62 : a≤62
            · exact FastProof161_62.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB63 : a≤63
              · exact FastProof161_63.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof161_64.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB66 : a≤66
          · by_cases HB65 : a≤65
            · exact FastProof161_65.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof161_66.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB67 : a≤67
            · exact FastProof161_67.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB68 : a≤68
              · exact FastProof161_68.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof161_69.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB74 : a≤74
        · by_cases HB71 : a≤71
          · by_cases HB70 : a≤70
            · exact FastProof161_70.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof161_71.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB72 : a≤72
            · exact FastProof161_72.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB73 : a≤73
              · exact FastProof161_73.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof161_74.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB76 : a≤76
          · by_cases HB75 : a≤75
            · exact FastProof161_75.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof161_76.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB77 : a≤77
            · exact FastProof161_77.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB78 : a≤78
              · exact FastProof161_78.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof161_79.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
end A359009.FastOrder161
