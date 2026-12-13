import FastProof137_1
import FastProof137_2
import FastProof137_3
import FastProof137_4
import FastProof137_5
import FastProof137_6
import FastProof137_7
import FastProof137_8
import FastProof137_9
import FastProof137_10
import FastProof137_11
import FastProof137_12
import FastProof137_13
import FastProof137_14
import FastProof137_15
import FastProof137_16
import FastProof137_17
import FastProof137_18
import FastProof137_19
import FastProof137_20
import FastProof137_21
import FastProof137_22
import FastProof137_23
import FastProof137_24
import FastProof137_25
import FastProof137_26
import FastProof137_27
import FastProof137_28
import FastProof137_29
import FastProof137_30
import FastProof137_31
import FastProof137_32
import FastProof137_33
import FastProof137_34
import FastProof137_35
import FastProof137_36
import FastProof137_37
import FastProof137_38
import FastProof137_39
import FastProof137_40
import FastProof137_41
import FastProof137_42
import FastProof137_43
import FastProof137_44
import FastProof137_45
import FastProof137_46
import FastProof137_47
import FastProof137_48
import FastProof137_49
import FastProof137_50
import FastProof137_51
import FastProof137_52
import FastProof137_53
import FastProof137_54
import FastProof137_55
import FastProof137_56
import FastProof137_57
import FastProof137_58
import FastProof137_59
import FastProof137_60
import FastProof137_61
import FastProof137_62
import FastProof137_63
import FastProof137_64
import FastProof137_65
import FastProof137_66
import FastProof137_67

namespace A359009.FastOrder137
open Lean.Grind Std A401089 ComplexPair OrderedRing OrderedCircle SupportFourier
open PhasePowersReplay FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay Vertices137 FastTree137
set_option maxHeartbeats 2000000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem all_reduced (P : Int→R×R) (O : P 0=(1,0))
    (A : ∀ i j,P (i+j)=cmul (P i) (P j))
    (U : normSq (P 1).1 (P 1).2=1) (Z : (P 137).2=0)
    (H : ∀ i : Int,0<i→i<137→0<(P i).2)
    (a b c : Nat) (La : 0<a) (ab : a<b) (bc : b<c) (cn : c<137)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 137 a b) :
    special a b c=true∨CutOrSingle 137 (fun i=>asPoint (P (2*(i:Int)))) a b c := by
  have V := supports P O A U Z H
  unfold firstLabel at lc
  unfold pastLabel at uc
  have HA : a≤67 := by omega
  by_cases HB33 : a≤33
  · by_cases HB16 : a≤16
    · by_cases HB8 : a≤8
      · by_cases HB4 : a≤4
        · by_cases HB2 : a≤2
          · by_cases HB1 : a≤1
            · exact FastProof137_1.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof137_2.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB3 : a≤3
            · exact FastProof137_3.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof137_4.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB6 : a≤6
          · by_cases HB5 : a≤5
            · exact FastProof137_5.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof137_6.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB7 : a≤7
            · exact FastProof137_7.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof137_8.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB12 : a≤12
        · by_cases HB10 : a≤10
          · by_cases HB9 : a≤9
            · exact FastProof137_9.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof137_10.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB11 : a≤11
            · exact FastProof137_11.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof137_12.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB14 : a≤14
          · by_cases HB13 : a≤13
            · exact FastProof137_13.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof137_14.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB15 : a≤15
            · exact FastProof137_15.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof137_16.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
    · by_cases HB24 : a≤24
      · by_cases HB20 : a≤20
        · by_cases HB18 : a≤18
          · by_cases HB17 : a≤17
            · exact FastProof137_17.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof137_18.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB19 : a≤19
            · exact FastProof137_19.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof137_20.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB22 : a≤22
          · by_cases HB21 : a≤21
            · exact FastProof137_21.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof137_22.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB23 : a≤23
            · exact FastProof137_23.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof137_24.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB28 : a≤28
        · by_cases HB26 : a≤26
          · by_cases HB25 : a≤25
            · exact FastProof137_25.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof137_26.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB27 : a≤27
            · exact FastProof137_27.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof137_28.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB30 : a≤30
          · by_cases HB29 : a≤29
            · exact FastProof137_29.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof137_30.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB31 : a≤31
            · exact FastProof137_31.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB32 : a≤32
              · exact FastProof137_32.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof137_33.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
  · by_cases HB50 : a≤50
    · by_cases HB41 : a≤41
      · by_cases HB37 : a≤37
        · by_cases HB35 : a≤35
          · by_cases HB34 : a≤34
            · exact FastProof137_34.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof137_35.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB36 : a≤36
            · exact FastProof137_36.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof137_37.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB39 : a≤39
          · by_cases HB38 : a≤38
            · exact FastProof137_38.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof137_39.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB40 : a≤40
            · exact FastProof137_40.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof137_41.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB45 : a≤45
        · by_cases HB43 : a≤43
          · by_cases HB42 : a≤42
            · exact FastProof137_42.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof137_43.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB44 : a≤44
            · exact FastProof137_44.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof137_45.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB47 : a≤47
          · by_cases HB46 : a≤46
            · exact FastProof137_46.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof137_47.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB48 : a≤48
            · exact FastProof137_48.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB49 : a≤49
              · exact FastProof137_49.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof137_50.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
    · by_cases HB58 : a≤58
      · by_cases HB54 : a≤54
        · by_cases HB52 : a≤52
          · by_cases HB51 : a≤51
            · exact FastProof137_51.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof137_52.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB53 : a≤53
            · exact FastProof137_53.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof137_54.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB56 : a≤56
          · by_cases HB55 : a≤55
            · exact FastProof137_55.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof137_56.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB57 : a≤57
            · exact FastProof137_57.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof137_58.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB62 : a≤62
        · by_cases HB60 : a≤60
          · by_cases HB59 : a≤59
            · exact FastProof137_59.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof137_60.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB61 : a≤61
            · exact FastProof137_61.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof137_62.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB64 : a≤64
          · by_cases HB63 : a≤63
            · exact FastProof137_63.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof137_64.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB65 : a≤65
            · exact FastProof137_65.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB66 : a≤66
              · exact FastProof137_66.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof137_67.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
end A359009.FastOrder137
