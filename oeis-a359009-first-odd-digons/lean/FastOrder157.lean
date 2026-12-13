import FastProof157_1
import FastProof157_2
import FastProof157_3
import FastProof157_4
import FastProof157_5
import FastProof157_6
import FastProof157_7
import FastProof157_8
import FastProof157_9
import FastProof157_10
import FastProof157_11
import FastProof157_12
import FastProof157_13
import FastProof157_14
import FastProof157_15
import FastProof157_16
import FastProof157_17
import FastProof157_18
import FastProof157_19
import FastProof157_20
import FastProof157_21
import FastProof157_22
import FastProof157_23
import FastProof157_24
import FastProof157_25
import FastProof157_26
import FastProof157_27
import FastProof157_28
import FastProof157_29
import FastProof157_30
import FastProof157_31
import FastProof157_32
import FastProof157_33
import FastProof157_34
import FastProof157_35
import FastProof157_36
import FastProof157_37
import FastProof157_38
import FastProof157_39
import FastProof157_40
import FastProof157_41
import FastProof157_42
import FastProof157_43
import FastProof157_44
import FastProof157_45
import FastProof157_46
import FastProof157_47
import FastProof157_48
import FastProof157_49
import FastProof157_50
import FastProof157_51
import FastProof157_52
import FastProof157_53
import FastProof157_54
import FastProof157_55
import FastProof157_56
import FastProof157_57
import FastProof157_58
import FastProof157_59
import FastProof157_60
import FastProof157_61
import FastProof157_62
import FastProof157_63
import FastProof157_64
import FastProof157_65
import FastProof157_66
import FastProof157_67
import FastProof157_68
import FastProof157_69
import FastProof157_70
import FastProof157_71
import FastProof157_72
import FastProof157_73
import FastProof157_74
import FastProof157_75
import FastProof157_76
import FastProof157_77

namespace A359009.FastOrder157
open Lean.Grind Std A401089 ComplexPair OrderedRing OrderedCircle SupportFourier
open PhasePowersReplay FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay Vertices157 FastTree157
set_option maxHeartbeats 2000000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem all_reduced (P : Int→R×R) (O : P 0=(1,0))
    (A : ∀ i j,P (i+j)=cmul (P i) (P j))
    (U : normSq (P 1).1 (P 1).2=1) (Z : (P 157).2=0)
    (H : ∀ i : Int,0<i→i<157→0<(P i).2)
    (a b c : Nat) (La : 0<a) (ab : a<b) (bc : b<c) (cn : c<157)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 157 a b) :
    special a b c=true∨CutOrSingle 157 (fun i=>asPoint (P (2*(i:Int)))) a b c := by
  have V := supports P O A U Z H
  unfold firstLabel at lc
  unfold pastLabel at uc
  have HA : a≤77 := by omega
  by_cases HB38 : a≤38
  · by_cases HB19 : a≤19
    · by_cases HB9 : a≤9
      · by_cases HB4 : a≤4
        · by_cases HB2 : a≤2
          · by_cases HB1 : a≤1
            · exact FastProof157_1.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof157_2.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB3 : a≤3
            · exact FastProof157_3.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof157_4.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB6 : a≤6
          · by_cases HB5 : a≤5
            · exact FastProof157_5.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof157_6.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB7 : a≤7
            · exact FastProof157_7.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB8 : a≤8
              · exact FastProof157_8.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof157_9.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB14 : a≤14
        · by_cases HB11 : a≤11
          · by_cases HB10 : a≤10
            · exact FastProof157_10.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof157_11.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB12 : a≤12
            · exact FastProof157_12.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB13 : a≤13
              · exact FastProof157_13.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof157_14.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB16 : a≤16
          · by_cases HB15 : a≤15
            · exact FastProof157_15.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof157_16.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB17 : a≤17
            · exact FastProof157_17.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB18 : a≤18
              · exact FastProof157_18.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof157_19.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
    · by_cases HB28 : a≤28
      · by_cases HB23 : a≤23
        · by_cases HB21 : a≤21
          · by_cases HB20 : a≤20
            · exact FastProof157_20.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof157_21.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB22 : a≤22
            · exact FastProof157_22.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof157_23.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB25 : a≤25
          · by_cases HB24 : a≤24
            · exact FastProof157_24.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof157_25.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB26 : a≤26
            · exact FastProof157_26.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB27 : a≤27
              · exact FastProof157_27.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof157_28.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB33 : a≤33
        · by_cases HB30 : a≤30
          · by_cases HB29 : a≤29
            · exact FastProof157_29.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof157_30.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB31 : a≤31
            · exact FastProof157_31.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB32 : a≤32
              · exact FastProof157_32.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof157_33.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB35 : a≤35
          · by_cases HB34 : a≤34
            · exact FastProof157_34.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof157_35.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB36 : a≤36
            · exact FastProof157_36.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB37 : a≤37
              · exact FastProof157_37.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof157_38.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
  · by_cases HB57 : a≤57
    · by_cases HB47 : a≤47
      · by_cases HB42 : a≤42
        · by_cases HB40 : a≤40
          · by_cases HB39 : a≤39
            · exact FastProof157_39.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof157_40.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB41 : a≤41
            · exact FastProof157_41.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof157_42.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB44 : a≤44
          · by_cases HB43 : a≤43
            · exact FastProof157_43.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof157_44.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB45 : a≤45
            · exact FastProof157_45.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB46 : a≤46
              · exact FastProof157_46.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof157_47.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB52 : a≤52
        · by_cases HB49 : a≤49
          · by_cases HB48 : a≤48
            · exact FastProof157_48.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof157_49.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB50 : a≤50
            · exact FastProof157_50.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB51 : a≤51
              · exact FastProof157_51.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof157_52.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB54 : a≤54
          · by_cases HB53 : a≤53
            · exact FastProof157_53.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof157_54.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB55 : a≤55
            · exact FastProof157_55.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB56 : a≤56
              · exact FastProof157_56.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof157_57.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
    · by_cases HB67 : a≤67
      · by_cases HB62 : a≤62
        · by_cases HB59 : a≤59
          · by_cases HB58 : a≤58
            · exact FastProof157_58.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof157_59.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB60 : a≤60
            · exact FastProof157_60.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB61 : a≤61
              · exact FastProof157_61.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof157_62.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB64 : a≤64
          · by_cases HB63 : a≤63
            · exact FastProof157_63.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof157_64.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB65 : a≤65
            · exact FastProof157_65.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB66 : a≤66
              · exact FastProof157_66.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof157_67.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB72 : a≤72
        · by_cases HB69 : a≤69
          · by_cases HB68 : a≤68
            · exact FastProof157_68.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof157_69.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB70 : a≤70
            · exact FastProof157_70.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB71 : a≤71
              · exact FastProof157_71.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof157_72.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB74 : a≤74
          · by_cases HB73 : a≤73
            · exact FastProof157_73.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof157_74.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB75 : a≤75
            · exact FastProof157_75.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB76 : a≤76
              · exact FastProof157_76.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof157_77.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
end A359009.FastOrder157
