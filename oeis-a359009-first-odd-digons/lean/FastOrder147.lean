import FastProof147_1
import FastProof147_2
import FastProof147_3
import FastProof147_4
import FastProof147_5
import FastProof147_6
import FastProof147_7
import FastProof147_8
import FastProof147_9
import FastProof147_10
import FastProof147_11
import FastProof147_12
import FastProof147_13
import FastProof147_14
import FastProof147_15
import FastProof147_16
import FastProof147_17
import FastProof147_18
import FastProof147_19
import FastProof147_20
import FastProof147_21
import FastProof147_22
import FastProof147_23
import FastProof147_24
import FastProof147_25
import FastProof147_26
import FastProof147_27
import FastProof147_28
import FastProof147_29
import FastProof147_30
import FastProof147_31
import FastProof147_32
import FastProof147_33
import FastProof147_34
import FastProof147_35
import FastProof147_36
import FastProof147_37
import FastProof147_38
import FastProof147_39
import FastProof147_40
import FastProof147_41
import FastProof147_42
import FastProof147_43
import FastProof147_44
import FastProof147_45
import FastProof147_46
import FastProof147_47
import FastProof147_48
import FastProof147_49
import FastProof147_50
import FastProof147_51
import FastProof147_52
import FastProof147_53
import FastProof147_54
import FastProof147_55
import FastProof147_56
import FastProof147_57
import FastProof147_58
import FastProof147_59
import FastProof147_60
import FastProof147_61
import FastProof147_62
import FastProof147_63
import FastProof147_64
import FastProof147_65
import FastProof147_66
import FastProof147_67
import FastProof147_68
import FastProof147_69
import FastProof147_70
import FastProof147_71
import FastProof147_72

namespace A359009.FastOrder147
open Lean.Grind Std A401089 ComplexPair OrderedRing OrderedCircle SupportFourier
open PhasePowersReplay FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay Vertices147 FastTree147
set_option maxHeartbeats 2000000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem all_reduced (P : Int→R×R) (O : P 0=(1,0))
    (A : ∀ i j,P (i+j)=cmul (P i) (P j))
    (U : normSq (P 1).1 (P 1).2=1) (Z : (P 147).2=0)
    (H : ∀ i : Int,0<i→i<147→0<(P i).2)
    (a b c : Nat) (La : 0<a) (ab : a<b) (bc : b<c) (cn : c<147)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 147 a b) :
    special a b c=true∨CutOrSingle 147 (fun i=>asPoint (P (2*(i:Int)))) a b c := by
  have V := supports P O A U Z H
  unfold firstLabel at lc
  unfold pastLabel at uc
  have HA : a≤72 := by omega
  by_cases HB36 : a≤36
  · by_cases HB18 : a≤18
    · by_cases HB9 : a≤9
      · by_cases HB4 : a≤4
        · by_cases HB2 : a≤2
          · by_cases HB1 : a≤1
            · exact FastProof147_1.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof147_2.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB3 : a≤3
            · exact FastProof147_3.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof147_4.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB6 : a≤6
          · by_cases HB5 : a≤5
            · exact FastProof147_5.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof147_6.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB7 : a≤7
            · exact FastProof147_7.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB8 : a≤8
              · exact FastProof147_8.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof147_9.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB13 : a≤13
        · by_cases HB11 : a≤11
          · by_cases HB10 : a≤10
            · exact FastProof147_10.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof147_11.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB12 : a≤12
            · exact FastProof147_12.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof147_13.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB15 : a≤15
          · by_cases HB14 : a≤14
            · exact FastProof147_14.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof147_15.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB16 : a≤16
            · exact FastProof147_16.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB17 : a≤17
              · exact FastProof147_17.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof147_18.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
    · by_cases HB27 : a≤27
      · by_cases HB22 : a≤22
        · by_cases HB20 : a≤20
          · by_cases HB19 : a≤19
            · exact FastProof147_19.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof147_20.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB21 : a≤21
            · exact FastProof147_21.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof147_22.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB24 : a≤24
          · by_cases HB23 : a≤23
            · exact FastProof147_23.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof147_24.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB25 : a≤25
            · exact FastProof147_25.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB26 : a≤26
              · exact FastProof147_26.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof147_27.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB31 : a≤31
        · by_cases HB29 : a≤29
          · by_cases HB28 : a≤28
            · exact FastProof147_28.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof147_29.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB30 : a≤30
            · exact FastProof147_30.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof147_31.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB33 : a≤33
          · by_cases HB32 : a≤32
            · exact FastProof147_32.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof147_33.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB34 : a≤34
            · exact FastProof147_34.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB35 : a≤35
              · exact FastProof147_35.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof147_36.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
  · by_cases HB54 : a≤54
    · by_cases HB45 : a≤45
      · by_cases HB40 : a≤40
        · by_cases HB38 : a≤38
          · by_cases HB37 : a≤37
            · exact FastProof147_37.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof147_38.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB39 : a≤39
            · exact FastProof147_39.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof147_40.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB42 : a≤42
          · by_cases HB41 : a≤41
            · exact FastProof147_41.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof147_42.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB43 : a≤43
            · exact FastProof147_43.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB44 : a≤44
              · exact FastProof147_44.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof147_45.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB49 : a≤49
        · by_cases HB47 : a≤47
          · by_cases HB46 : a≤46
            · exact FastProof147_46.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof147_47.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB48 : a≤48
            · exact FastProof147_48.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof147_49.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB51 : a≤51
          · by_cases HB50 : a≤50
            · exact FastProof147_50.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof147_51.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB52 : a≤52
            · exact FastProof147_52.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB53 : a≤53
              · exact FastProof147_53.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof147_54.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
    · by_cases HB63 : a≤63
      · by_cases HB58 : a≤58
        · by_cases HB56 : a≤56
          · by_cases HB55 : a≤55
            · exact FastProof147_55.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof147_56.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB57 : a≤57
            · exact FastProof147_57.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof147_58.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB60 : a≤60
          · by_cases HB59 : a≤59
            · exact FastProof147_59.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof147_60.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB61 : a≤61
            · exact FastProof147_61.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB62 : a≤62
              · exact FastProof147_62.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof147_63.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB67 : a≤67
        · by_cases HB65 : a≤65
          · by_cases HB64 : a≤64
            · exact FastProof147_64.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof147_65.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB66 : a≤66
            · exact FastProof147_66.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof147_67.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB69 : a≤69
          · by_cases HB68 : a≤68
            · exact FastProof147_68.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof147_69.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB70 : a≤70
            · exact FastProof147_70.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB71 : a≤71
              · exact FastProof147_71.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof147_72.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
end A359009.FastOrder147
