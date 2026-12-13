import FastProof133_1
import FastProof133_2
import FastProof133_3
import FastProof133_4
import FastProof133_5
import FastProof133_6
import FastProof133_7
import FastProof133_8
import FastProof133_9
import FastProof133_10
import FastProof133_11
import FastProof133_12
import FastProof133_13
import FastProof133_14
import FastProof133_15
import FastProof133_16
import FastProof133_17
import FastProof133_18
import FastProof133_19
import FastProof133_20
import FastProof133_21
import FastProof133_22
import FastProof133_23
import FastProof133_24
import FastProof133_25
import FastProof133_26
import FastProof133_27
import FastProof133_28
import FastProof133_29
import FastProof133_30
import FastProof133_31
import FastProof133_32
import FastProof133_33
import FastProof133_34
import FastProof133_35
import FastProof133_36
import FastProof133_37
import FastProof133_38
import FastProof133_39
import FastProof133_40
import FastProof133_41
import FastProof133_42
import FastProof133_43
import FastProof133_44
import FastProof133_45
import FastProof133_46
import FastProof133_47
import FastProof133_48
import FastProof133_49
import FastProof133_50
import FastProof133_51
import FastProof133_52
import FastProof133_53
import FastProof133_54
import FastProof133_55
import FastProof133_56
import FastProof133_57
import FastProof133_58
import FastProof133_59
import FastProof133_60
import FastProof133_61
import FastProof133_62
import FastProof133_63
import FastProof133_64
import FastProof133_65

namespace A359009.FastOrder133
open Lean.Grind Std A401089 ComplexPair OrderedRing OrderedCircle SupportFourier
open PhasePowersReplay FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay Vertices133 FastTree133
set_option maxHeartbeats 2000000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem all_reduced (P : Int→R×R) (O : P 0=(1,0))
    (A : ∀ i j,P (i+j)=cmul (P i) (P j))
    (U : normSq (P 1).1 (P 1).2=1) (Z : (P 133).2=0)
    (H : ∀ i : Int,0<i→i<133→0<(P i).2)
    (a b c : Nat) (La : 0<a) (ab : a<b) (bc : b<c) (cn : c<133)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 133 a b) :
    special a b c=true∨CutOrSingle 133 (fun i=>asPoint (P (2*(i:Int)))) a b c := by
  have V := supports P O A U Z H
  unfold firstLabel at lc
  unfold pastLabel at uc
  have HA : a≤65 := by omega
  by_cases HB32 : a≤32
  · by_cases HB16 : a≤16
    · by_cases HB8 : a≤8
      · by_cases HB4 : a≤4
        · by_cases HB2 : a≤2
          · by_cases HB1 : a≤1
            · exact FastProof133_1.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof133_2.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB3 : a≤3
            · exact FastProof133_3.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof133_4.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB6 : a≤6
          · by_cases HB5 : a≤5
            · exact FastProof133_5.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof133_6.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB7 : a≤7
            · exact FastProof133_7.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof133_8.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB12 : a≤12
        · by_cases HB10 : a≤10
          · by_cases HB9 : a≤9
            · exact FastProof133_9.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof133_10.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB11 : a≤11
            · exact FastProof133_11.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof133_12.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB14 : a≤14
          · by_cases HB13 : a≤13
            · exact FastProof133_13.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof133_14.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB15 : a≤15
            · exact FastProof133_15.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof133_16.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
    · by_cases HB24 : a≤24
      · by_cases HB20 : a≤20
        · by_cases HB18 : a≤18
          · by_cases HB17 : a≤17
            · exact FastProof133_17.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof133_18.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB19 : a≤19
            · exact FastProof133_19.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof133_20.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB22 : a≤22
          · by_cases HB21 : a≤21
            · exact FastProof133_21.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof133_22.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB23 : a≤23
            · exact FastProof133_23.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof133_24.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB28 : a≤28
        · by_cases HB26 : a≤26
          · by_cases HB25 : a≤25
            · exact FastProof133_25.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof133_26.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB27 : a≤27
            · exact FastProof133_27.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof133_28.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB30 : a≤30
          · by_cases HB29 : a≤29
            · exact FastProof133_29.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof133_30.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB31 : a≤31
            · exact FastProof133_31.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof133_32.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
  · by_cases HB48 : a≤48
    · by_cases HB40 : a≤40
      · by_cases HB36 : a≤36
        · by_cases HB34 : a≤34
          · by_cases HB33 : a≤33
            · exact FastProof133_33.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof133_34.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB35 : a≤35
            · exact FastProof133_35.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof133_36.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB38 : a≤38
          · by_cases HB37 : a≤37
            · exact FastProof133_37.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof133_38.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB39 : a≤39
            · exact FastProof133_39.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof133_40.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB44 : a≤44
        · by_cases HB42 : a≤42
          · by_cases HB41 : a≤41
            · exact FastProof133_41.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof133_42.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB43 : a≤43
            · exact FastProof133_43.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof133_44.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB46 : a≤46
          · by_cases HB45 : a≤45
            · exact FastProof133_45.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof133_46.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB47 : a≤47
            · exact FastProof133_47.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof133_48.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
    · by_cases HB56 : a≤56
      · by_cases HB52 : a≤52
        · by_cases HB50 : a≤50
          · by_cases HB49 : a≤49
            · exact FastProof133_49.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof133_50.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB51 : a≤51
            · exact FastProof133_51.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof133_52.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB54 : a≤54
          · by_cases HB53 : a≤53
            · exact FastProof133_53.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof133_54.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB55 : a≤55
            · exact FastProof133_55.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof133_56.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB60 : a≤60
        · by_cases HB58 : a≤58
          · by_cases HB57 : a≤57
            · exact FastProof133_57.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof133_58.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB59 : a≤59
            · exact FastProof133_59.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof133_60.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB62 : a≤62
          · by_cases HB61 : a≤61
            · exact FastProof133_61.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof133_62.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB63 : a≤63
            · exact FastProof133_63.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB64 : a≤64
              · exact FastProof133_64.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof133_65.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
end A359009.FastOrder133
