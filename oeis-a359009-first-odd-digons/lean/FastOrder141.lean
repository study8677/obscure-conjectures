import FastProof141_1
import FastProof141_2
import FastProof141_3
import FastProof141_4
import FastProof141_5
import FastProof141_6
import FastProof141_7
import FastProof141_8
import FastProof141_9
import FastProof141_10
import FastProof141_11
import FastProof141_12
import FastProof141_13
import FastProof141_14
import FastProof141_15
import FastProof141_16
import FastProof141_17
import FastProof141_18
import FastProof141_19
import FastProof141_20
import FastProof141_21
import FastProof141_22
import FastProof141_23
import FastProof141_24
import FastProof141_25
import FastProof141_26
import FastProof141_27
import FastProof141_28
import FastProof141_29
import FastProof141_30
import FastProof141_31
import FastProof141_32
import FastProof141_33
import FastProof141_34
import FastProof141_35
import FastProof141_36
import FastProof141_37
import FastProof141_38
import FastProof141_39
import FastProof141_40
import FastProof141_41
import FastProof141_42
import FastProof141_43
import FastProof141_44
import FastProof141_45
import FastProof141_46
import FastProof141_47
import FastProof141_48
import FastProof141_49
import FastProof141_50
import FastProof141_51
import FastProof141_52
import FastProof141_53
import FastProof141_54
import FastProof141_55
import FastProof141_56
import FastProof141_57
import FastProof141_58
import FastProof141_59
import FastProof141_60
import FastProof141_61
import FastProof141_62
import FastProof141_63
import FastProof141_64
import FastProof141_65
import FastProof141_66
import FastProof141_67
import FastProof141_68
import FastProof141_69

namespace A359009.FastOrder141
open Lean.Grind Std A401089 ComplexPair OrderedRing OrderedCircle SupportFourier
open PhasePowersReplay FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay Vertices141 FastTree141
set_option maxHeartbeats 2000000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem all_reduced (P : Int→R×R) (O : P 0=(1,0))
    (A : ∀ i j,P (i+j)=cmul (P i) (P j))
    (U : normSq (P 1).1 (P 1).2=1) (Z : (P 141).2=0)
    (H : ∀ i : Int,0<i→i<141→0<(P i).2)
    (a b c : Nat) (La : 0<a) (ab : a<b) (bc : b<c) (cn : c<141)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 141 a b) :
    special a b c=true∨CutOrSingle 141 (fun i=>asPoint (P (2*(i:Int)))) a b c := by
  have V := supports P O A U Z H
  unfold firstLabel at lc
  unfold pastLabel at uc
  have HA : a≤69 := by omega
  by_cases HB34 : a≤34
  · by_cases HB17 : a≤17
    · by_cases HB8 : a≤8
      · by_cases HB4 : a≤4
        · by_cases HB2 : a≤2
          · by_cases HB1 : a≤1
            · exact FastProof141_1.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof141_2.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB3 : a≤3
            · exact FastProof141_3.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof141_4.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB6 : a≤6
          · by_cases HB5 : a≤5
            · exact FastProof141_5.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof141_6.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB7 : a≤7
            · exact FastProof141_7.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof141_8.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB12 : a≤12
        · by_cases HB10 : a≤10
          · by_cases HB9 : a≤9
            · exact FastProof141_9.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof141_10.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB11 : a≤11
            · exact FastProof141_11.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof141_12.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB14 : a≤14
          · by_cases HB13 : a≤13
            · exact FastProof141_13.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof141_14.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB15 : a≤15
            · exact FastProof141_15.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB16 : a≤16
              · exact FastProof141_16.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof141_17.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
    · by_cases HB25 : a≤25
      · by_cases HB21 : a≤21
        · by_cases HB19 : a≤19
          · by_cases HB18 : a≤18
            · exact FastProof141_18.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof141_19.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB20 : a≤20
            · exact FastProof141_20.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof141_21.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB23 : a≤23
          · by_cases HB22 : a≤22
            · exact FastProof141_22.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof141_23.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB24 : a≤24
            · exact FastProof141_24.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof141_25.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB29 : a≤29
        · by_cases HB27 : a≤27
          · by_cases HB26 : a≤26
            · exact FastProof141_26.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof141_27.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB28 : a≤28
            · exact FastProof141_28.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof141_29.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB31 : a≤31
          · by_cases HB30 : a≤30
            · exact FastProof141_30.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof141_31.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB32 : a≤32
            · exact FastProof141_32.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB33 : a≤33
              · exact FastProof141_33.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof141_34.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
  · by_cases HB51 : a≤51
    · by_cases HB42 : a≤42
      · by_cases HB38 : a≤38
        · by_cases HB36 : a≤36
          · by_cases HB35 : a≤35
            · exact FastProof141_35.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof141_36.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB37 : a≤37
            · exact FastProof141_37.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof141_38.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB40 : a≤40
          · by_cases HB39 : a≤39
            · exact FastProof141_39.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof141_40.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB41 : a≤41
            · exact FastProof141_41.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof141_42.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB46 : a≤46
        · by_cases HB44 : a≤44
          · by_cases HB43 : a≤43
            · exact FastProof141_43.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof141_44.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB45 : a≤45
            · exact FastProof141_45.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof141_46.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB48 : a≤48
          · by_cases HB47 : a≤47
            · exact FastProof141_47.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof141_48.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB49 : a≤49
            · exact FastProof141_49.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB50 : a≤50
              · exact FastProof141_50.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof141_51.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
    · by_cases HB60 : a≤60
      · by_cases HB55 : a≤55
        · by_cases HB53 : a≤53
          · by_cases HB52 : a≤52
            · exact FastProof141_52.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof141_53.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB54 : a≤54
            · exact FastProof141_54.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof141_55.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB57 : a≤57
          · by_cases HB56 : a≤56
            · exact FastProof141_56.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof141_57.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB58 : a≤58
            · exact FastProof141_58.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB59 : a≤59
              · exact FastProof141_59.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof141_60.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB64 : a≤64
        · by_cases HB62 : a≤62
          · by_cases HB61 : a≤61
            · exact FastProof141_61.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof141_62.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB63 : a≤63
            · exact FastProof141_63.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof141_64.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB66 : a≤66
          · by_cases HB65 : a≤65
            · exact FastProof141_65.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof141_66.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB67 : a≤67
            · exact FastProof141_67.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB68 : a≤68
              · exact FastProof141_68.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof141_69.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
end A359009.FastOrder141
