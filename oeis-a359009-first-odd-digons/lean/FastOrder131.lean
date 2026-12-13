import FastProof131_1
import FastProof131_2
import FastProof131_3
import FastProof131_4
import FastProof131_5
import FastProof131_6
import FastProof131_7
import FastProof131_8
import FastProof131_9
import FastProof131_10
import FastProof131_11
import FastProof131_12
import FastProof131_13
import FastProof131_14
import FastProof131_15
import FastProof131_16
import FastProof131_17
import FastProof131_18
import FastProof131_19
import FastProof131_20
import FastProof131_21
import FastProof131_22
import FastProof131_23
import FastProof131_24
import FastProof131_25
import FastProof131_26
import FastProof131_27
import FastProof131_28
import FastProof131_29
import FastProof131_30
import FastProof131_31
import FastProof131_32
import FastProof131_33
import FastProof131_34
import FastProof131_35
import FastProof131_36
import FastProof131_37
import FastProof131_38
import FastProof131_39
import FastProof131_40
import FastProof131_41
import FastProof131_42
import FastProof131_43
import FastProof131_44
import FastProof131_45
import FastProof131_46
import FastProof131_47
import FastProof131_48
import FastProof131_49
import FastProof131_50
import FastProof131_51
import FastProof131_52
import FastProof131_53
import FastProof131_54
import FastProof131_55
import FastProof131_56
import FastProof131_57
import FastProof131_58
import FastProof131_59
import FastProof131_60
import FastProof131_61
import FastProof131_62
import FastProof131_63
import FastProof131_64

namespace A359009.FastOrder131
open Lean.Grind Std A401089 ComplexPair OrderedRing OrderedCircle SupportFourier
open PhasePowersReplay FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay Vertices131 FastTree131
set_option maxHeartbeats 2000000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem all_reduced (P : Int→R×R) (O : P 0=(1,0))
    (A : ∀ i j,P (i+j)=cmul (P i) (P j))
    (U : normSq (P 1).1 (P 1).2=1) (Z : (P 131).2=0)
    (H : ∀ i : Int,0<i→i<131→0<(P i).2)
    (a b c : Nat) (La : 0<a) (ab : a<b) (bc : b<c) (cn : c<131)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 131 a b) :
    special a b c=true∨CutOrSingle 131 (fun i=>asPoint (P (2*(i:Int)))) a b c := by
  have V := supports P O A U Z H
  unfold firstLabel at lc
  unfold pastLabel at uc
  have HA : a≤64 := by omega
  by_cases HB32 : a≤32
  · by_cases HB16 : a≤16
    · by_cases HB8 : a≤8
      · by_cases HB4 : a≤4
        · by_cases HB2 : a≤2
          · by_cases HB1 : a≤1
            · exact FastProof131_1.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof131_2.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB3 : a≤3
            · exact FastProof131_3.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof131_4.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB6 : a≤6
          · by_cases HB5 : a≤5
            · exact FastProof131_5.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof131_6.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB7 : a≤7
            · exact FastProof131_7.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof131_8.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB12 : a≤12
        · by_cases HB10 : a≤10
          · by_cases HB9 : a≤9
            · exact FastProof131_9.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof131_10.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB11 : a≤11
            · exact FastProof131_11.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof131_12.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB14 : a≤14
          · by_cases HB13 : a≤13
            · exact FastProof131_13.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof131_14.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB15 : a≤15
            · exact FastProof131_15.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof131_16.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
    · by_cases HB24 : a≤24
      · by_cases HB20 : a≤20
        · by_cases HB18 : a≤18
          · by_cases HB17 : a≤17
            · exact FastProof131_17.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof131_18.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB19 : a≤19
            · exact FastProof131_19.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof131_20.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB22 : a≤22
          · by_cases HB21 : a≤21
            · exact FastProof131_21.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof131_22.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB23 : a≤23
            · exact FastProof131_23.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof131_24.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB28 : a≤28
        · by_cases HB26 : a≤26
          · by_cases HB25 : a≤25
            · exact FastProof131_25.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof131_26.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB27 : a≤27
            · exact FastProof131_27.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof131_28.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB30 : a≤30
          · by_cases HB29 : a≤29
            · exact FastProof131_29.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof131_30.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB31 : a≤31
            · exact FastProof131_31.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof131_32.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
  · by_cases HB48 : a≤48
    · by_cases HB40 : a≤40
      · by_cases HB36 : a≤36
        · by_cases HB34 : a≤34
          · by_cases HB33 : a≤33
            · exact FastProof131_33.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof131_34.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB35 : a≤35
            · exact FastProof131_35.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof131_36.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB38 : a≤38
          · by_cases HB37 : a≤37
            · exact FastProof131_37.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof131_38.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB39 : a≤39
            · exact FastProof131_39.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof131_40.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB44 : a≤44
        · by_cases HB42 : a≤42
          · by_cases HB41 : a≤41
            · exact FastProof131_41.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof131_42.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB43 : a≤43
            · exact FastProof131_43.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof131_44.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB46 : a≤46
          · by_cases HB45 : a≤45
            · exact FastProof131_45.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof131_46.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB47 : a≤47
            · exact FastProof131_47.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof131_48.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
    · by_cases HB56 : a≤56
      · by_cases HB52 : a≤52
        · by_cases HB50 : a≤50
          · by_cases HB49 : a≤49
            · exact FastProof131_49.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof131_50.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB51 : a≤51
            · exact FastProof131_51.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof131_52.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB54 : a≤54
          · by_cases HB53 : a≤53
            · exact FastProof131_53.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof131_54.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB55 : a≤55
            · exact FastProof131_55.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof131_56.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB60 : a≤60
        · by_cases HB58 : a≤58
          · by_cases HB57 : a≤57
            · exact FastProof131_57.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof131_58.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB59 : a≤59
            · exact FastProof131_59.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof131_60.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB62 : a≤62
          · by_cases HB61 : a≤61
            · exact FastProof131_61.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof131_62.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB63 : a≤63
            · exact FastProof131_63.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof131_64.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
end A359009.FastOrder131
