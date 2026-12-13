import FastProof129_1
import FastProof129_2
import FastProof129_3
import FastProof129_4
import FastProof129_5
import FastProof129_6
import FastProof129_7
import FastProof129_8
import FastProof129_9
import FastProof129_10
import FastProof129_11
import FastProof129_12
import FastProof129_13
import FastProof129_14
import FastProof129_15
import FastProof129_16
import FastProof129_17
import FastProof129_18
import FastProof129_19
import FastProof129_20
import FastProof129_21
import FastProof129_22
import FastProof129_23
import FastProof129_24
import FastProof129_25
import FastProof129_26
import FastProof129_27
import FastProof129_28
import FastProof129_29
import FastProof129_30
import FastProof129_31
import FastProof129_32
import FastProof129_33
import FastProof129_34
import FastProof129_35
import FastProof129_36
import FastProof129_37
import FastProof129_38
import FastProof129_39
import FastProof129_40
import FastProof129_41
import FastProof129_42
import FastProof129_43
import FastProof129_44
import FastProof129_45
import FastProof129_46
import FastProof129_47
import FastProof129_48
import FastProof129_49
import FastProof129_50
import FastProof129_51
import FastProof129_52
import FastProof129_53
import FastProof129_54
import FastProof129_55
import FastProof129_56
import FastProof129_57
import FastProof129_58
import FastProof129_59
import FastProof129_60
import FastProof129_61
import FastProof129_62
import FastProof129_63

namespace A359009.FastOrder129
open Lean.Grind Std A401089 ComplexPair OrderedRing OrderedCircle SupportFourier
open PhasePowersReplay FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay Vertices129 FastTree129
set_option maxHeartbeats 2000000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem all_reduced (P : Int→R×R) (O : P 0=(1,0))
    (A : ∀ i j,P (i+j)=cmul (P i) (P j))
    (U : normSq (P 1).1 (P 1).2=1) (Z : (P 129).2=0)
    (H : ∀ i : Int,0<i→i<129→0<(P i).2)
    (a b c : Nat) (La : 0<a) (ab : a<b) (bc : b<c) (cn : c<129)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 129 a b) :
    special a b c=true∨CutOrSingle 129 (fun i=>asPoint (P (2*(i:Int)))) a b c := by
  have V := supports P O A U Z H
  unfold firstLabel at lc
  unfold pastLabel at uc
  have HA : a≤63 := by omega
  by_cases HB31 : a≤31
  · by_cases HB15 : a≤15
    · by_cases HB7 : a≤7
      · by_cases HB3 : a≤3
        · by_cases HB1 : a≤1
          · exact FastProof129_1.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB2 : a≤2
            · exact FastProof129_2.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof129_3.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB5 : a≤5
          · by_cases HB4 : a≤4
            · exact FastProof129_4.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof129_5.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB6 : a≤6
            · exact FastProof129_6.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof129_7.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB11 : a≤11
        · by_cases HB9 : a≤9
          · by_cases HB8 : a≤8
            · exact FastProof129_8.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof129_9.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB10 : a≤10
            · exact FastProof129_10.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof129_11.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB13 : a≤13
          · by_cases HB12 : a≤12
            · exact FastProof129_12.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof129_13.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB14 : a≤14
            · exact FastProof129_14.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof129_15.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
    · by_cases HB23 : a≤23
      · by_cases HB19 : a≤19
        · by_cases HB17 : a≤17
          · by_cases HB16 : a≤16
            · exact FastProof129_16.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof129_17.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB18 : a≤18
            · exact FastProof129_18.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof129_19.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB21 : a≤21
          · by_cases HB20 : a≤20
            · exact FastProof129_20.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof129_21.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB22 : a≤22
            · exact FastProof129_22.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof129_23.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB27 : a≤27
        · by_cases HB25 : a≤25
          · by_cases HB24 : a≤24
            · exact FastProof129_24.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof129_25.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB26 : a≤26
            · exact FastProof129_26.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof129_27.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB29 : a≤29
          · by_cases HB28 : a≤28
            · exact FastProof129_28.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof129_29.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB30 : a≤30
            · exact FastProof129_30.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof129_31.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
  · by_cases HB47 : a≤47
    · by_cases HB39 : a≤39
      · by_cases HB35 : a≤35
        · by_cases HB33 : a≤33
          · by_cases HB32 : a≤32
            · exact FastProof129_32.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof129_33.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB34 : a≤34
            · exact FastProof129_34.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof129_35.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB37 : a≤37
          · by_cases HB36 : a≤36
            · exact FastProof129_36.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof129_37.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB38 : a≤38
            · exact FastProof129_38.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof129_39.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB43 : a≤43
        · by_cases HB41 : a≤41
          · by_cases HB40 : a≤40
            · exact FastProof129_40.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof129_41.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB42 : a≤42
            · exact FastProof129_42.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof129_43.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB45 : a≤45
          · by_cases HB44 : a≤44
            · exact FastProof129_44.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof129_45.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB46 : a≤46
            · exact FastProof129_46.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof129_47.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
    · by_cases HB55 : a≤55
      · by_cases HB51 : a≤51
        · by_cases HB49 : a≤49
          · by_cases HB48 : a≤48
            · exact FastProof129_48.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof129_49.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB50 : a≤50
            · exact FastProof129_50.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof129_51.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB53 : a≤53
          · by_cases HB52 : a≤52
            · exact FastProof129_52.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof129_53.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB54 : a≤54
            · exact FastProof129_54.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof129_55.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB59 : a≤59
        · by_cases HB57 : a≤57
          · by_cases HB56 : a≤56
            · exact FastProof129_56.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof129_57.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB58 : a≤58
            · exact FastProof129_58.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof129_59.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB61 : a≤61
          · by_cases HB60 : a≤60
            · exact FastProof129_60.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof129_61.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB62 : a≤62
            · exact FastProof129_62.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof129_63.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
end A359009.FastOrder129
