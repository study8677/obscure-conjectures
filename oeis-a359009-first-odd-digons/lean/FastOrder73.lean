import FastProof73_1
import FastProof73_2
import FastProof73_3
import FastProof73_4
import FastProof73_5
import FastProof73_6
import FastProof73_7
import FastProof73_8
import FastProof73_9
import FastProof73_10
import FastProof73_11
import FastProof73_12
import FastProof73_13
import FastProof73_14
import FastProof73_15
import FastProof73_16
import FastProof73_17
import FastProof73_18
import FastProof73_19
import FastProof73_20
import FastProof73_21
import FastProof73_22
import FastProof73_23
import FastProof73_24
import FastProof73_25
import FastProof73_26
import FastProof73_27
import FastProof73_28
import FastProof73_29
import FastProof73_30
import FastProof73_31
import FastProof73_32
import FastProof73_33
import FastProof73_34
import FastProof73_35

namespace A359009.FastOrder73
open Lean.Grind Std A401089 ComplexPair OrderedRing OrderedCircle SupportFourier
open PhasePowersReplay FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay Vertices73 FastTree73
set_option maxHeartbeats 2000000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem all_reduced (P : Int→R×R) (O : P 0=(1,0))
    (A : ∀ i j,P (i+j)=cmul (P i) (P j))
    (U : normSq (P 1).1 (P 1).2=1) (Z : (P 73).2=0)
    (H : ∀ i : Int,0<i→i<73→0<(P i).2)
    (a b c : Nat) (La : 0<a) (ab : a<b) (bc : b<c) (cn : c<73)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 73 a b) :
    special a b c=true∨CutOrSingle 73 (fun i=>asPoint (P (2*(i:Int)))) a b c := by
  have V := supports P O A U Z H
  unfold firstLabel at lc
  unfold pastLabel at uc
  have HA : a≤35 := by omega
  by_cases HB17 : a≤17
  · by_cases HB8 : a≤8
    · by_cases HB4 : a≤4
      · by_cases HB2 : a≤2
        · by_cases HB1 : a≤1
          · exact FastProof73_1.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · exact FastProof73_2.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB3 : a≤3
          · exact FastProof73_3.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · exact FastProof73_4.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB6 : a≤6
        · by_cases HB5 : a≤5
          · exact FastProof73_5.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · exact FastProof73_6.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB7 : a≤7
          · exact FastProof73_7.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · exact FastProof73_8.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
    · by_cases HB12 : a≤12
      · by_cases HB10 : a≤10
        · by_cases HB9 : a≤9
          · exact FastProof73_9.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · exact FastProof73_10.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB11 : a≤11
          · exact FastProof73_11.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · exact FastProof73_12.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB14 : a≤14
        · by_cases HB13 : a≤13
          · exact FastProof73_13.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · exact FastProof73_14.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB15 : a≤15
          · exact FastProof73_15.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB16 : a≤16
            · exact FastProof73_16.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof73_17.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
  · by_cases HB26 : a≤26
    · by_cases HB21 : a≤21
      · by_cases HB19 : a≤19
        · by_cases HB18 : a≤18
          · exact FastProof73_18.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · exact FastProof73_19.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB20 : a≤20
          · exact FastProof73_20.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · exact FastProof73_21.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB23 : a≤23
        · by_cases HB22 : a≤22
          · exact FastProof73_22.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · exact FastProof73_23.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB24 : a≤24
          · exact FastProof73_24.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB25 : a≤25
            · exact FastProof73_25.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof73_26.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
    · by_cases HB30 : a≤30
      · by_cases HB28 : a≤28
        · by_cases HB27 : a≤27
          · exact FastProof73_27.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · exact FastProof73_28.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB29 : a≤29
          · exact FastProof73_29.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · exact FastProof73_30.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB32 : a≤32
        · by_cases HB31 : a≤31
          · exact FastProof73_31.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · exact FastProof73_32.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB33 : a≤33
          · exact FastProof73_33.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB34 : a≤34
            · exact FastProof73_34.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof73_35.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
end A359009.FastOrder73
