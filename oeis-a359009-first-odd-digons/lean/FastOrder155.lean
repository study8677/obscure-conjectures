import FastProof155_1
import FastProof155_2
import FastProof155_3
import FastProof155_4
import FastProof155_5
import FastProof155_6
import FastProof155_7
import FastProof155_8
import FastProof155_9
import FastProof155_10
import FastProof155_11
import FastProof155_12
import FastProof155_13
import FastProof155_14
import FastProof155_15
import FastProof155_16
import FastProof155_17
import FastProof155_18
import FastProof155_19
import FastProof155_20
import FastProof155_21
import FastProof155_22
import FastProof155_23
import FastProof155_24
import FastProof155_25
import FastProof155_26
import FastProof155_27
import FastProof155_28
import FastProof155_29
import FastProof155_30
import FastProof155_31
import FastProof155_32
import FastProof155_33
import FastProof155_34
import FastProof155_35
import FastProof155_36
import FastProof155_37
import FastProof155_38
import FastProof155_39
import FastProof155_40
import FastProof155_41
import FastProof155_42
import FastProof155_43
import FastProof155_44
import FastProof155_45
import FastProof155_46
import FastProof155_47
import FastProof155_48
import FastProof155_49
import FastProof155_50
import FastProof155_51
import FastProof155_52
import FastProof155_53
import FastProof155_54
import FastProof155_55
import FastProof155_56
import FastProof155_57
import FastProof155_58
import FastProof155_59
import FastProof155_60
import FastProof155_61
import FastProof155_62
import FastProof155_63
import FastProof155_64
import FastProof155_65
import FastProof155_66
import FastProof155_67
import FastProof155_68
import FastProof155_69
import FastProof155_70
import FastProof155_71
import FastProof155_72
import FastProof155_73
import FastProof155_74
import FastProof155_75
import FastProof155_76

namespace A359009.FastOrder155
open Lean.Grind Std A401089 ComplexPair OrderedRing OrderedCircle SupportFourier
open PhasePowersReplay FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay Vertices155 FastTree155
set_option maxHeartbeats 2000000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem all_reduced (P : Int→R×R) (O : P 0=(1,0))
    (A : ∀ i j,P (i+j)=cmul (P i) (P j))
    (U : normSq (P 1).1 (P 1).2=1) (Z : (P 155).2=0)
    (H : ∀ i : Int,0<i→i<155→0<(P i).2)
    (a b c : Nat) (La : 0<a) (ab : a<b) (bc : b<c) (cn : c<155)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 155 a b) :
    special a b c=true∨CutOrSingle 155 (fun i=>asPoint (P (2*(i:Int)))) a b c := by
  have V := supports P O A U Z H
  unfold firstLabel at lc
  unfold pastLabel at uc
  have HA : a≤76 := by omega
  by_cases HB38 : a≤38
  · by_cases HB19 : a≤19
    · by_cases HB9 : a≤9
      · by_cases HB4 : a≤4
        · by_cases HB2 : a≤2
          · by_cases HB1 : a≤1
            · exact FastProof155_1.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof155_2.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB3 : a≤3
            · exact FastProof155_3.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof155_4.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB6 : a≤6
          · by_cases HB5 : a≤5
            · exact FastProof155_5.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof155_6.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB7 : a≤7
            · exact FastProof155_7.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB8 : a≤8
              · exact FastProof155_8.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof155_9.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB14 : a≤14
        · by_cases HB11 : a≤11
          · by_cases HB10 : a≤10
            · exact FastProof155_10.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof155_11.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB12 : a≤12
            · exact FastProof155_12.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB13 : a≤13
              · exact FastProof155_13.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof155_14.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB16 : a≤16
          · by_cases HB15 : a≤15
            · exact FastProof155_15.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof155_16.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB17 : a≤17
            · exact FastProof155_17.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB18 : a≤18
              · exact FastProof155_18.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof155_19.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
    · by_cases HB28 : a≤28
      · by_cases HB23 : a≤23
        · by_cases HB21 : a≤21
          · by_cases HB20 : a≤20
            · exact FastProof155_20.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof155_21.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB22 : a≤22
            · exact FastProof155_22.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof155_23.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB25 : a≤25
          · by_cases HB24 : a≤24
            · exact FastProof155_24.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof155_25.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB26 : a≤26
            · exact FastProof155_26.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB27 : a≤27
              · exact FastProof155_27.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof155_28.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB33 : a≤33
        · by_cases HB30 : a≤30
          · by_cases HB29 : a≤29
            · exact FastProof155_29.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof155_30.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB31 : a≤31
            · exact FastProof155_31.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB32 : a≤32
              · exact FastProof155_32.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof155_33.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB35 : a≤35
          · by_cases HB34 : a≤34
            · exact FastProof155_34.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof155_35.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB36 : a≤36
            · exact FastProof155_36.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB37 : a≤37
              · exact FastProof155_37.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof155_38.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
  · by_cases HB57 : a≤57
    · by_cases HB47 : a≤47
      · by_cases HB42 : a≤42
        · by_cases HB40 : a≤40
          · by_cases HB39 : a≤39
            · exact FastProof155_39.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof155_40.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB41 : a≤41
            · exact FastProof155_41.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof155_42.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB44 : a≤44
          · by_cases HB43 : a≤43
            · exact FastProof155_43.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof155_44.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB45 : a≤45
            · exact FastProof155_45.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB46 : a≤46
              · exact FastProof155_46.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof155_47.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB52 : a≤52
        · by_cases HB49 : a≤49
          · by_cases HB48 : a≤48
            · exact FastProof155_48.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof155_49.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB50 : a≤50
            · exact FastProof155_50.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB51 : a≤51
              · exact FastProof155_51.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof155_52.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB54 : a≤54
          · by_cases HB53 : a≤53
            · exact FastProof155_53.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof155_54.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB55 : a≤55
            · exact FastProof155_55.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB56 : a≤56
              · exact FastProof155_56.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof155_57.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
    · by_cases HB66 : a≤66
      · by_cases HB61 : a≤61
        · by_cases HB59 : a≤59
          · by_cases HB58 : a≤58
            · exact FastProof155_58.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof155_59.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB60 : a≤60
            · exact FastProof155_60.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof155_61.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB63 : a≤63
          · by_cases HB62 : a≤62
            · exact FastProof155_62.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof155_63.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB64 : a≤64
            · exact FastProof155_64.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB65 : a≤65
              · exact FastProof155_65.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof155_66.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB71 : a≤71
        · by_cases HB68 : a≤68
          · by_cases HB67 : a≤67
            · exact FastProof155_67.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof155_68.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB69 : a≤69
            · exact FastProof155_69.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB70 : a≤70
              · exact FastProof155_70.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof155_71.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB73 : a≤73
          · by_cases HB72 : a≤72
            · exact FastProof155_72.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof155_73.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB74 : a≤74
            · exact FastProof155_74.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB75 : a≤75
              · exact FastProof155_75.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof155_76.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
end A359009.FastOrder155
