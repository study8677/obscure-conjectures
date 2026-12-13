import FastProof71_1
import FastProof71_2
import FastProof71_3
import FastProof71_4
import FastProof71_5
import FastProof71_6
import FastProof71_7
import FastProof71_8
import FastProof71_9
import FastProof71_10
import FastProof71_11
import FastProof71_12
import FastProof71_13
import FastProof71_14
import FastProof71_15
import FastProof71_16
import FastProof71_17
import FastProof71_18
import FastProof71_19
import FastProof71_20
import FastProof71_21
import FastProof71_22
import FastProof71_23
import FastProof71_24
import FastProof71_25
import FastProof71_26
import FastProof71_27
import FastProof71_28
import FastProof71_29
import FastProof71_30
import FastProof71_31
import FastProof71_32
import FastProof71_33
import FastProof71_34

namespace A359009.FastOrder71
open Lean.Grind Std A401089 ComplexPair OrderedRing OrderedCircle SupportFourier
open PhasePowersReplay FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay Vertices71 FastTree71
set_option maxHeartbeats 2000000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem all_reduced (P : Int→R×R) (O : P 0=(1,0))
    (A : ∀ i j,P (i+j)=cmul (P i) (P j))
    (U : normSq (P 1).1 (P 1).2=1) (Z : (P 71).2=0)
    (H : ∀ i : Int,0<i→i<71→0<(P i).2)
    (a b c : Nat) (La : 0<a) (ab : a<b) (bc : b<c) (cn : c<71)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 71 a b) :
    special a b c=true∨CutOrSingle 71 (fun i=>asPoint (P (2*(i:Int)))) a b c := by
  have V := supports P O A U Z H
  unfold firstLabel at lc
  unfold pastLabel at uc
  have HA : a≤34 := by omega
  by_cases HB17 : a≤17
  · by_cases HB8 : a≤8
    · by_cases HB4 : a≤4
      · by_cases HB2 : a≤2
        · by_cases HB1 : a≤1
          · exact FastProof71_1.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · exact FastProof71_2.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB3 : a≤3
          · exact FastProof71_3.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · exact FastProof71_4.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB6 : a≤6
        · by_cases HB5 : a≤5
          · exact FastProof71_5.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · exact FastProof71_6.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB7 : a≤7
          · exact FastProof71_7.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · exact FastProof71_8.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
    · by_cases HB12 : a≤12
      · by_cases HB10 : a≤10
        · by_cases HB9 : a≤9
          · exact FastProof71_9.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · exact FastProof71_10.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB11 : a≤11
          · exact FastProof71_11.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · exact FastProof71_12.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB14 : a≤14
        · by_cases HB13 : a≤13
          · exact FastProof71_13.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · exact FastProof71_14.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB15 : a≤15
          · exact FastProof71_15.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB16 : a≤16
            · exact FastProof71_16.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof71_17.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
  · by_cases HB25 : a≤25
    · by_cases HB21 : a≤21
      · by_cases HB19 : a≤19
        · by_cases HB18 : a≤18
          · exact FastProof71_18.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · exact FastProof71_19.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB20 : a≤20
          · exact FastProof71_20.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · exact FastProof71_21.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB23 : a≤23
        · by_cases HB22 : a≤22
          · exact FastProof71_22.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · exact FastProof71_23.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB24 : a≤24
          · exact FastProof71_24.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · exact FastProof71_25.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
    · by_cases HB29 : a≤29
      · by_cases HB27 : a≤27
        · by_cases HB26 : a≤26
          · exact FastProof71_26.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · exact FastProof71_27.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB28 : a≤28
          · exact FastProof71_28.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · exact FastProof71_29.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB31 : a≤31
        · by_cases HB30 : a≤30
          · exact FastProof71_30.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · exact FastProof71_31.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB32 : a≤32
          · exact FastProof71_32.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB33 : a≤33
            · exact FastProof71_33.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof71_34.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
end A359009.FastOrder71
