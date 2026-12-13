import FastProof127_1
import FastProof127_2
import FastProof127_3
import FastProof127_4
import FastProof127_5
import FastProof127_6
import FastProof127_7
import FastProof127_8
import FastProof127_9
import FastProof127_10
import FastProof127_11
import FastProof127_12
import FastProof127_13
import FastProof127_14
import FastProof127_15
import FastProof127_16
import FastProof127_17
import FastProof127_18
import FastProof127_19
import FastProof127_20
import FastProof127_21
import FastProof127_22
import FastProof127_23
import FastProof127_24
import FastProof127_25
import FastProof127_26
import FastProof127_27
import FastProof127_28
import FastProof127_29
import FastProof127_30
import FastProof127_31
import FastProof127_32
import FastProof127_33
import FastProof127_34
import FastProof127_35
import FastProof127_36
import FastProof127_37
import FastProof127_38
import FastProof127_39
import FastProof127_40
import FastProof127_41
import FastProof127_42
import FastProof127_43
import FastProof127_44
import FastProof127_45
import FastProof127_46
import FastProof127_47
import FastProof127_48
import FastProof127_49
import FastProof127_50
import FastProof127_51
import FastProof127_52
import FastProof127_53
import FastProof127_54
import FastProof127_55
import FastProof127_56
import FastProof127_57
import FastProof127_58
import FastProof127_59
import FastProof127_60
import FastProof127_61
import FastProof127_62

namespace A359009.FastOrder127
open Lean.Grind Std A401089 ComplexPair OrderedRing OrderedCircle SupportFourier
open PhasePowersReplay FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay Vertices127 FastTree127
set_option maxHeartbeats 2000000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem all_reduced (P : Int→R×R) (O : P 0=(1,0))
    (A : ∀ i j,P (i+j)=cmul (P i) (P j))
    (U : normSq (P 1).1 (P 1).2=1) (Z : (P 127).2=0)
    (H : ∀ i : Int,0<i→i<127→0<(P i).2)
    (a b c : Nat) (La : 0<a) (ab : a<b) (bc : b<c) (cn : c<127)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 127 a b) :
    special a b c=true∨CutOrSingle 127 (fun i=>asPoint (P (2*(i:Int)))) a b c := by
  have V := supports P O A U Z H
  unfold firstLabel at lc
  unfold pastLabel at uc
  have HA : a≤62 := by omega
  by_cases HB31 : a≤31
  · by_cases HB15 : a≤15
    · by_cases HB7 : a≤7
      · by_cases HB3 : a≤3
        · by_cases HB1 : a≤1
          · exact FastProof127_1.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB2 : a≤2
            · exact FastProof127_2.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof127_3.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB5 : a≤5
          · by_cases HB4 : a≤4
            · exact FastProof127_4.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof127_5.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB6 : a≤6
            · exact FastProof127_6.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof127_7.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB11 : a≤11
        · by_cases HB9 : a≤9
          · by_cases HB8 : a≤8
            · exact FastProof127_8.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof127_9.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB10 : a≤10
            · exact FastProof127_10.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof127_11.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB13 : a≤13
          · by_cases HB12 : a≤12
            · exact FastProof127_12.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof127_13.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB14 : a≤14
            · exact FastProof127_14.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof127_15.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
    · by_cases HB23 : a≤23
      · by_cases HB19 : a≤19
        · by_cases HB17 : a≤17
          · by_cases HB16 : a≤16
            · exact FastProof127_16.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof127_17.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB18 : a≤18
            · exact FastProof127_18.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof127_19.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB21 : a≤21
          · by_cases HB20 : a≤20
            · exact FastProof127_20.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof127_21.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB22 : a≤22
            · exact FastProof127_22.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof127_23.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB27 : a≤27
        · by_cases HB25 : a≤25
          · by_cases HB24 : a≤24
            · exact FastProof127_24.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof127_25.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB26 : a≤26
            · exact FastProof127_26.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof127_27.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB29 : a≤29
          · by_cases HB28 : a≤28
            · exact FastProof127_28.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof127_29.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB30 : a≤30
            · exact FastProof127_30.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof127_31.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
  · by_cases HB46 : a≤46
    · by_cases HB38 : a≤38
      · by_cases HB34 : a≤34
        · by_cases HB32 : a≤32
          · exact FastProof127_32.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB33 : a≤33
            · exact FastProof127_33.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof127_34.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB36 : a≤36
          · by_cases HB35 : a≤35
            · exact FastProof127_35.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof127_36.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB37 : a≤37
            · exact FastProof127_37.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof127_38.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB42 : a≤42
        · by_cases HB40 : a≤40
          · by_cases HB39 : a≤39
            · exact FastProof127_39.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof127_40.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB41 : a≤41
            · exact FastProof127_41.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof127_42.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB44 : a≤44
          · by_cases HB43 : a≤43
            · exact FastProof127_43.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof127_44.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB45 : a≤45
            · exact FastProof127_45.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof127_46.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
    · by_cases HB54 : a≤54
      · by_cases HB50 : a≤50
        · by_cases HB48 : a≤48
          · by_cases HB47 : a≤47
            · exact FastProof127_47.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof127_48.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB49 : a≤49
            · exact FastProof127_49.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof127_50.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB52 : a≤52
          · by_cases HB51 : a≤51
            · exact FastProof127_51.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof127_52.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB53 : a≤53
            · exact FastProof127_53.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof127_54.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB58 : a≤58
        · by_cases HB56 : a≤56
          · by_cases HB55 : a≤55
            · exact FastProof127_55.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof127_56.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB57 : a≤57
            · exact FastProof127_57.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof127_58.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB60 : a≤60
          · by_cases HB59 : a≤59
            · exact FastProof127_59.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof127_60.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB61 : a≤61
            · exact FastProof127_61.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof127_62.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
end A359009.FastOrder127
