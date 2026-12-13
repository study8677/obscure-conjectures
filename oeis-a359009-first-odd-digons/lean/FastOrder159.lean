import FastProof159_1
import FastProof159_2
import FastProof159_3
import FastProof159_4
import FastProof159_5
import FastProof159_6
import FastProof159_7
import FastProof159_8
import FastProof159_9
import FastProof159_10
import FastProof159_11
import FastProof159_12
import FastProof159_13
import FastProof159_14
import FastProof159_15
import FastProof159_16
import FastProof159_17
import FastProof159_18
import FastProof159_19
import FastProof159_20
import FastProof159_21
import FastProof159_22
import FastProof159_23
import FastProof159_24
import FastProof159_25
import FastProof159_26
import FastProof159_27
import FastProof159_28
import FastProof159_29
import FastProof159_30
import FastProof159_31
import FastProof159_32
import FastProof159_33
import FastProof159_34
import FastProof159_35
import FastProof159_36
import FastProof159_37
import FastProof159_38
import FastProof159_39
import FastProof159_40
import FastProof159_41
import FastProof159_42
import FastProof159_43
import FastProof159_44
import FastProof159_45
import FastProof159_46
import FastProof159_47
import FastProof159_48
import FastProof159_49
import FastProof159_50
import FastProof159_51
import FastProof159_52
import FastProof159_53
import FastProof159_54
import FastProof159_55
import FastProof159_56
import FastProof159_57
import FastProof159_58
import FastProof159_59
import FastProof159_60
import FastProof159_61
import FastProof159_62
import FastProof159_63
import FastProof159_64
import FastProof159_65
import FastProof159_66
import FastProof159_67
import FastProof159_68
import FastProof159_69
import FastProof159_70
import FastProof159_71
import FastProof159_72
import FastProof159_73
import FastProof159_74
import FastProof159_75
import FastProof159_76
import FastProof159_77
import FastProof159_78

namespace A359009.FastOrder159
open Lean.Grind Std A401089 ComplexPair OrderedRing OrderedCircle SupportFourier
open PhasePowersReplay FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay Vertices159 FastTree159
set_option maxHeartbeats 2000000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem all_reduced (P : Int→R×R) (O : P 0=(1,0))
    (A : ∀ i j,P (i+j)=cmul (P i) (P j))
    (U : normSq (P 1).1 (P 1).2=1) (Z : (P 159).2=0)
    (H : ∀ i : Int,0<i→i<159→0<(P i).2)
    (a b c : Nat) (La : 0<a) (ab : a<b) (bc : b<c) (cn : c<159)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 159 a b) :
    special a b c=true∨CutOrSingle 159 (fun i=>asPoint (P (2*(i:Int)))) a b c := by
  have V := supports P O A U Z H
  unfold firstLabel at lc
  unfold pastLabel at uc
  have HA : a≤78 := by omega
  by_cases HB39 : a≤39
  · by_cases HB19 : a≤19
    · by_cases HB9 : a≤9
      · by_cases HB4 : a≤4
        · by_cases HB2 : a≤2
          · by_cases HB1 : a≤1
            · exact FastProof159_1.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof159_2.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB3 : a≤3
            · exact FastProof159_3.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof159_4.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB6 : a≤6
          · by_cases HB5 : a≤5
            · exact FastProof159_5.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof159_6.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB7 : a≤7
            · exact FastProof159_7.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB8 : a≤8
              · exact FastProof159_8.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof159_9.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB14 : a≤14
        · by_cases HB11 : a≤11
          · by_cases HB10 : a≤10
            · exact FastProof159_10.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof159_11.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB12 : a≤12
            · exact FastProof159_12.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB13 : a≤13
              · exact FastProof159_13.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof159_14.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB16 : a≤16
          · by_cases HB15 : a≤15
            · exact FastProof159_15.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof159_16.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB17 : a≤17
            · exact FastProof159_17.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB18 : a≤18
              · exact FastProof159_18.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof159_19.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
    · by_cases HB29 : a≤29
      · by_cases HB24 : a≤24
        · by_cases HB21 : a≤21
          · by_cases HB20 : a≤20
            · exact FastProof159_20.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof159_21.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB22 : a≤22
            · exact FastProof159_22.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB23 : a≤23
              · exact FastProof159_23.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof159_24.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB26 : a≤26
          · by_cases HB25 : a≤25
            · exact FastProof159_25.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof159_26.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB27 : a≤27
            · exact FastProof159_27.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB28 : a≤28
              · exact FastProof159_28.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof159_29.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB34 : a≤34
        · by_cases HB31 : a≤31
          · by_cases HB30 : a≤30
            · exact FastProof159_30.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof159_31.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB32 : a≤32
            · exact FastProof159_32.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB33 : a≤33
              · exact FastProof159_33.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof159_34.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB36 : a≤36
          · by_cases HB35 : a≤35
            · exact FastProof159_35.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof159_36.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB37 : a≤37
            · exact FastProof159_37.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB38 : a≤38
              · exact FastProof159_38.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof159_39.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
  · by_cases HB58 : a≤58
    · by_cases HB48 : a≤48
      · by_cases HB43 : a≤43
        · by_cases HB41 : a≤41
          · by_cases HB40 : a≤40
            · exact FastProof159_40.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof159_41.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB42 : a≤42
            · exact FastProof159_42.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof159_43.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB45 : a≤45
          · by_cases HB44 : a≤44
            · exact FastProof159_44.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof159_45.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB46 : a≤46
            · exact FastProof159_46.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB47 : a≤47
              · exact FastProof159_47.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof159_48.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB53 : a≤53
        · by_cases HB50 : a≤50
          · by_cases HB49 : a≤49
            · exact FastProof159_49.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof159_50.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB51 : a≤51
            · exact FastProof159_51.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB52 : a≤52
              · exact FastProof159_52.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof159_53.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB55 : a≤55
          · by_cases HB54 : a≤54
            · exact FastProof159_54.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof159_55.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB56 : a≤56
            · exact FastProof159_56.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB57 : a≤57
              · exact FastProof159_57.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof159_58.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
    · by_cases HB68 : a≤68
      · by_cases HB63 : a≤63
        · by_cases HB60 : a≤60
          · by_cases HB59 : a≤59
            · exact FastProof159_59.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof159_60.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB61 : a≤61
            · exact FastProof159_61.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB62 : a≤62
              · exact FastProof159_62.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof159_63.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB65 : a≤65
          · by_cases HB64 : a≤64
            · exact FastProof159_64.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof159_65.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB66 : a≤66
            · exact FastProof159_66.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB67 : a≤67
              · exact FastProof159_67.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof159_68.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB73 : a≤73
        · by_cases HB70 : a≤70
          · by_cases HB69 : a≤69
            · exact FastProof159_69.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof159_70.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB71 : a≤71
            · exact FastProof159_71.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB72 : a≤72
              · exact FastProof159_72.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof159_73.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB75 : a≤75
          · by_cases HB74 : a≤74
            · exact FastProof159_74.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof159_75.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB76 : a≤76
            · exact FastProof159_76.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB77 : a≤77
              · exact FastProof159_77.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof159_78.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
end A359009.FastOrder159
