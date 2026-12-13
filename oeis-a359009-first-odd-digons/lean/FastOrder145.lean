import FastProof145_1
import FastProof145_2
import FastProof145_3
import FastProof145_4
import FastProof145_5
import FastProof145_6
import FastProof145_7
import FastProof145_8
import FastProof145_9
import FastProof145_10
import FastProof145_11
import FastProof145_12
import FastProof145_13
import FastProof145_14
import FastProof145_15
import FastProof145_16
import FastProof145_17
import FastProof145_18
import FastProof145_19
import FastProof145_20
import FastProof145_21
import FastProof145_22
import FastProof145_23
import FastProof145_24
import FastProof145_25
import FastProof145_26
import FastProof145_27
import FastProof145_28
import FastProof145_29
import FastProof145_30
import FastProof145_31
import FastProof145_32
import FastProof145_33
import FastProof145_34
import FastProof145_35
import FastProof145_36
import FastProof145_37
import FastProof145_38
import FastProof145_39
import FastProof145_40
import FastProof145_41
import FastProof145_42
import FastProof145_43
import FastProof145_44
import FastProof145_45
import FastProof145_46
import FastProof145_47
import FastProof145_48
import FastProof145_49
import FastProof145_50
import FastProof145_51
import FastProof145_52
import FastProof145_53
import FastProof145_54
import FastProof145_55
import FastProof145_56
import FastProof145_57
import FastProof145_58
import FastProof145_59
import FastProof145_60
import FastProof145_61
import FastProof145_62
import FastProof145_63
import FastProof145_64
import FastProof145_65
import FastProof145_66
import FastProof145_67
import FastProof145_68
import FastProof145_69
import FastProof145_70
import FastProof145_71

namespace A359009.FastOrder145
open Lean.Grind Std A401089 ComplexPair OrderedRing OrderedCircle SupportFourier
open PhasePowersReplay FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay Vertices145 FastTree145
set_option maxHeartbeats 2000000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem all_reduced (P : Int→R×R) (O : P 0=(1,0))
    (A : ∀ i j,P (i+j)=cmul (P i) (P j))
    (U : normSq (P 1).1 (P 1).2=1) (Z : (P 145).2=0)
    (H : ∀ i : Int,0<i→i<145→0<(P i).2)
    (a b c : Nat) (La : 0<a) (ab : a<b) (bc : b<c) (cn : c<145)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 145 a b) :
    special a b c=true∨CutOrSingle 145 (fun i=>asPoint (P (2*(i:Int)))) a b c := by
  have V := supports P O A U Z H
  unfold firstLabel at lc
  unfold pastLabel at uc
  have HA : a≤71 := by omega
  by_cases HB35 : a≤35
  · by_cases HB17 : a≤17
    · by_cases HB8 : a≤8
      · by_cases HB4 : a≤4
        · by_cases HB2 : a≤2
          · by_cases HB1 : a≤1
            · exact FastProof145_1.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof145_2.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB3 : a≤3
            · exact FastProof145_3.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof145_4.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB6 : a≤6
          · by_cases HB5 : a≤5
            · exact FastProof145_5.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof145_6.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB7 : a≤7
            · exact FastProof145_7.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof145_8.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB12 : a≤12
        · by_cases HB10 : a≤10
          · by_cases HB9 : a≤9
            · exact FastProof145_9.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof145_10.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB11 : a≤11
            · exact FastProof145_11.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof145_12.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB14 : a≤14
          · by_cases HB13 : a≤13
            · exact FastProof145_13.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof145_14.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB15 : a≤15
            · exact FastProof145_15.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB16 : a≤16
              · exact FastProof145_16.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof145_17.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
    · by_cases HB26 : a≤26
      · by_cases HB21 : a≤21
        · by_cases HB19 : a≤19
          · by_cases HB18 : a≤18
            · exact FastProof145_18.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof145_19.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB20 : a≤20
            · exact FastProof145_20.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof145_21.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB23 : a≤23
          · by_cases HB22 : a≤22
            · exact FastProof145_22.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof145_23.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB24 : a≤24
            · exact FastProof145_24.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB25 : a≤25
              · exact FastProof145_25.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof145_26.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB30 : a≤30
        · by_cases HB28 : a≤28
          · by_cases HB27 : a≤27
            · exact FastProof145_27.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof145_28.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB29 : a≤29
            · exact FastProof145_29.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof145_30.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB32 : a≤32
          · by_cases HB31 : a≤31
            · exact FastProof145_31.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof145_32.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB33 : a≤33
            · exact FastProof145_33.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB34 : a≤34
              · exact FastProof145_34.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof145_35.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
  · by_cases HB53 : a≤53
    · by_cases HB44 : a≤44
      · by_cases HB39 : a≤39
        · by_cases HB37 : a≤37
          · by_cases HB36 : a≤36
            · exact FastProof145_36.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof145_37.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB38 : a≤38
            · exact FastProof145_38.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof145_39.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB41 : a≤41
          · by_cases HB40 : a≤40
            · exact FastProof145_40.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof145_41.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB42 : a≤42
            · exact FastProof145_42.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB43 : a≤43
              · exact FastProof145_43.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof145_44.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB48 : a≤48
        · by_cases HB46 : a≤46
          · by_cases HB45 : a≤45
            · exact FastProof145_45.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof145_46.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB47 : a≤47
            · exact FastProof145_47.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof145_48.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB50 : a≤50
          · by_cases HB49 : a≤49
            · exact FastProof145_49.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof145_50.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB51 : a≤51
            · exact FastProof145_51.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB52 : a≤52
              · exact FastProof145_52.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof145_53.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
    · by_cases HB62 : a≤62
      · by_cases HB57 : a≤57
        · by_cases HB55 : a≤55
          · by_cases HB54 : a≤54
            · exact FastProof145_54.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof145_55.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB56 : a≤56
            · exact FastProof145_56.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof145_57.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB59 : a≤59
          · by_cases HB58 : a≤58
            · exact FastProof145_58.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof145_59.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB60 : a≤60
            · exact FastProof145_60.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB61 : a≤61
              · exact FastProof145_61.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof145_62.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB66 : a≤66
        · by_cases HB64 : a≤64
          · by_cases HB63 : a≤63
            · exact FastProof145_63.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof145_64.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB65 : a≤65
            · exact FastProof145_65.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof145_66.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB68 : a≤68
          · by_cases HB67 : a≤67
            · exact FastProof145_67.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof145_68.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB69 : a≤69
            · exact FastProof145_69.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB70 : a≤70
              · exact FastProof145_70.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof145_71.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
end A359009.FastOrder145
