import FastProof163_1
import FastProof163_2
import FastProof163_3
import FastProof163_4
import FastProof163_5
import FastProof163_6
import FastProof163_7
import FastProof163_8
import FastProof163_9
import FastProof163_10
import FastProof163_11
import FastProof163_12
import FastProof163_13
import FastProof163_14
import FastProof163_15
import FastProof163_16
import FastProof163_17
import FastProof163_18
import FastProof163_19
import FastProof163_20
import FastProof163_21
import FastProof163_22
import FastProof163_23
import FastProof163_24
import FastProof163_25
import FastProof163_26
import FastProof163_27
import FastProof163_28
import FastProof163_29
import FastProof163_30
import FastProof163_31
import FastProof163_32
import FastProof163_33
import FastProof163_34
import FastProof163_35
import FastProof163_36
import FastProof163_37
import FastProof163_38
import FastProof163_39
import FastProof163_40
import FastProof163_41
import FastProof163_42
import FastProof163_43
import FastProof163_44
import FastProof163_45
import FastProof163_46
import FastProof163_47
import FastProof163_48
import FastProof163_49
import FastProof163_50
import FastProof163_51
import FastProof163_52
import FastProof163_53
import FastProof163_54
import FastProof163_55
import FastProof163_56
import FastProof163_57
import FastProof163_58
import FastProof163_59
import FastProof163_60
import FastProof163_61
import FastProof163_62
import FastProof163_63
import FastProof163_64
import FastProof163_65
import FastProof163_66
import FastProof163_67
import FastProof163_68
import FastProof163_69
import FastProof163_70
import FastProof163_71
import FastProof163_72
import FastProof163_73
import FastProof163_74
import FastProof163_75
import FastProof163_76
import FastProof163_77
import FastProof163_78
import FastProof163_79
import FastProof163_80

namespace A359009.FastOrder163
open Lean.Grind Std A401089 ComplexPair OrderedRing OrderedCircle SupportFourier
open PhasePowersReplay FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay Vertices163 FastTree163
set_option maxHeartbeats 2000000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem all_reduced (P : Int→R×R) (O : P 0=(1,0))
    (A : ∀ i j,P (i+j)=cmul (P i) (P j))
    (U : normSq (P 1).1 (P 1).2=1) (Z : (P 163).2=0)
    (H : ∀ i : Int,0<i→i<163→0<(P i).2)
    (a b c : Nat) (La : 0<a) (ab : a<b) (bc : b<c) (cn : c<163)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 163 a b) :
    special a b c=true∨CutOrSingle 163 (fun i=>asPoint (P (2*(i:Int)))) a b c := by
  have V := supports P O A U Z H
  unfold firstLabel at lc
  unfold pastLabel at uc
  have HA : a≤80 := by omega
  by_cases HB40 : a≤40
  · by_cases HB20 : a≤20
    · by_cases HB10 : a≤10
      · by_cases HB5 : a≤5
        · by_cases HB2 : a≤2
          · by_cases HB1 : a≤1
            · exact FastProof163_1.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof163_2.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB3 : a≤3
            · exact FastProof163_3.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB4 : a≤4
              · exact FastProof163_4.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof163_5.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB7 : a≤7
          · by_cases HB6 : a≤6
            · exact FastProof163_6.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof163_7.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB8 : a≤8
            · exact FastProof163_8.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB9 : a≤9
              · exact FastProof163_9.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof163_10.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB15 : a≤15
        · by_cases HB12 : a≤12
          · by_cases HB11 : a≤11
            · exact FastProof163_11.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof163_12.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB13 : a≤13
            · exact FastProof163_13.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB14 : a≤14
              · exact FastProof163_14.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof163_15.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB17 : a≤17
          · by_cases HB16 : a≤16
            · exact FastProof163_16.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof163_17.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB18 : a≤18
            · exact FastProof163_18.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB19 : a≤19
              · exact FastProof163_19.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof163_20.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
    · by_cases HB30 : a≤30
      · by_cases HB25 : a≤25
        · by_cases HB22 : a≤22
          · by_cases HB21 : a≤21
            · exact FastProof163_21.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof163_22.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB23 : a≤23
            · exact FastProof163_23.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB24 : a≤24
              · exact FastProof163_24.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof163_25.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB27 : a≤27
          · by_cases HB26 : a≤26
            · exact FastProof163_26.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof163_27.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB28 : a≤28
            · exact FastProof163_28.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB29 : a≤29
              · exact FastProof163_29.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof163_30.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB35 : a≤35
        · by_cases HB32 : a≤32
          · by_cases HB31 : a≤31
            · exact FastProof163_31.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof163_32.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB33 : a≤33
            · exact FastProof163_33.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB34 : a≤34
              · exact FastProof163_34.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof163_35.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB37 : a≤37
          · by_cases HB36 : a≤36
            · exact FastProof163_36.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof163_37.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB38 : a≤38
            · exact FastProof163_38.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB39 : a≤39
              · exact FastProof163_39.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof163_40.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
  · by_cases HB60 : a≤60
    · by_cases HB50 : a≤50
      · by_cases HB45 : a≤45
        · by_cases HB42 : a≤42
          · by_cases HB41 : a≤41
            · exact FastProof163_41.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof163_42.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB43 : a≤43
            · exact FastProof163_43.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB44 : a≤44
              · exact FastProof163_44.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof163_45.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB47 : a≤47
          · by_cases HB46 : a≤46
            · exact FastProof163_46.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof163_47.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB48 : a≤48
            · exact FastProof163_48.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB49 : a≤49
              · exact FastProof163_49.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof163_50.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB55 : a≤55
        · by_cases HB52 : a≤52
          · by_cases HB51 : a≤51
            · exact FastProof163_51.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof163_52.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB53 : a≤53
            · exact FastProof163_53.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB54 : a≤54
              · exact FastProof163_54.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof163_55.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB57 : a≤57
          · by_cases HB56 : a≤56
            · exact FastProof163_56.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof163_57.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB58 : a≤58
            · exact FastProof163_58.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB59 : a≤59
              · exact FastProof163_59.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof163_60.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
    · by_cases HB70 : a≤70
      · by_cases HB65 : a≤65
        · by_cases HB62 : a≤62
          · by_cases HB61 : a≤61
            · exact FastProof163_61.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof163_62.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB63 : a≤63
            · exact FastProof163_63.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB64 : a≤64
              · exact FastProof163_64.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof163_65.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB67 : a≤67
          · by_cases HB66 : a≤66
            · exact FastProof163_66.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof163_67.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB68 : a≤68
            · exact FastProof163_68.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB69 : a≤69
              · exact FastProof163_69.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof163_70.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB75 : a≤75
        · by_cases HB72 : a≤72
          · by_cases HB71 : a≤71
            · exact FastProof163_71.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof163_72.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB73 : a≤73
            · exact FastProof163_73.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB74 : a≤74
              · exact FastProof163_74.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof163_75.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB77 : a≤77
          · by_cases HB76 : a≤76
            · exact FastProof163_76.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof163_77.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB78 : a≤78
            · exact FastProof163_78.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB79 : a≤79
              · exact FastProof163_79.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof163_80.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
end A359009.FastOrder163
