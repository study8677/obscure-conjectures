import FastProof143_1
import FastProof143_2
import FastProof143_3
import FastProof143_4
import FastProof143_5
import FastProof143_6
import FastProof143_7
import FastProof143_8
import FastProof143_9
import FastProof143_10
import FastProof143_11
import FastProof143_12
import FastProof143_13
import FastProof143_14
import FastProof143_15
import FastProof143_16
import FastProof143_17
import FastProof143_18
import FastProof143_19
import FastProof143_20
import FastProof143_21
import FastProof143_22
import FastProof143_23
import FastProof143_24
import FastProof143_25
import FastProof143_26
import FastProof143_27
import FastProof143_28
import FastProof143_29
import FastProof143_30
import FastProof143_31
import FastProof143_32
import FastProof143_33
import FastProof143_34
import FastProof143_35
import FastProof143_36
import FastProof143_37
import FastProof143_38
import FastProof143_39
import FastProof143_40
import FastProof143_41
import FastProof143_42
import FastProof143_43
import FastProof143_44
import FastProof143_45
import FastProof143_46
import FastProof143_47
import FastProof143_48
import FastProof143_49
import FastProof143_50
import FastProof143_51
import FastProof143_52
import FastProof143_53
import FastProof143_54
import FastProof143_55
import FastProof143_56
import FastProof143_57
import FastProof143_58
import FastProof143_59
import FastProof143_60
import FastProof143_61
import FastProof143_62
import FastProof143_63
import FastProof143_64
import FastProof143_65
import FastProof143_66
import FastProof143_67
import FastProof143_68
import FastProof143_69
import FastProof143_70

namespace A359009.FastOrder143
open Lean.Grind Std A401089 ComplexPair OrderedRing OrderedCircle SupportFourier
open PhasePowersReplay FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay Vertices143 FastTree143
set_option maxHeartbeats 2000000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem all_reduced (P : Int→R×R) (O : P 0=(1,0))
    (A : ∀ i j,P (i+j)=cmul (P i) (P j))
    (U : normSq (P 1).1 (P 1).2=1) (Z : (P 143).2=0)
    (H : ∀ i : Int,0<i→i<143→0<(P i).2)
    (a b c : Nat) (La : 0<a) (ab : a<b) (bc : b<c) (cn : c<143)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 143 a b) :
    special a b c=true∨CutOrSingle 143 (fun i=>asPoint (P (2*(i:Int)))) a b c := by
  have V := supports P O A U Z H
  unfold firstLabel at lc
  unfold pastLabel at uc
  have HA : a≤70 := by omega
  by_cases HB35 : a≤35
  · by_cases HB17 : a≤17
    · by_cases HB8 : a≤8
      · by_cases HB4 : a≤4
        · by_cases HB2 : a≤2
          · by_cases HB1 : a≤1
            · exact FastProof143_1.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof143_2.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB3 : a≤3
            · exact FastProof143_3.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof143_4.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB6 : a≤6
          · by_cases HB5 : a≤5
            · exact FastProof143_5.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof143_6.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB7 : a≤7
            · exact FastProof143_7.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof143_8.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB12 : a≤12
        · by_cases HB10 : a≤10
          · by_cases HB9 : a≤9
            · exact FastProof143_9.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof143_10.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB11 : a≤11
            · exact FastProof143_11.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof143_12.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB14 : a≤14
          · by_cases HB13 : a≤13
            · exact FastProof143_13.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof143_14.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB15 : a≤15
            · exact FastProof143_15.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB16 : a≤16
              · exact FastProof143_16.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof143_17.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
    · by_cases HB26 : a≤26
      · by_cases HB21 : a≤21
        · by_cases HB19 : a≤19
          · by_cases HB18 : a≤18
            · exact FastProof143_18.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof143_19.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB20 : a≤20
            · exact FastProof143_20.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof143_21.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB23 : a≤23
          · by_cases HB22 : a≤22
            · exact FastProof143_22.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof143_23.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB24 : a≤24
            · exact FastProof143_24.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB25 : a≤25
              · exact FastProof143_25.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof143_26.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB30 : a≤30
        · by_cases HB28 : a≤28
          · by_cases HB27 : a≤27
            · exact FastProof143_27.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof143_28.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB29 : a≤29
            · exact FastProof143_29.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof143_30.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB32 : a≤32
          · by_cases HB31 : a≤31
            · exact FastProof143_31.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof143_32.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB33 : a≤33
            · exact FastProof143_33.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB34 : a≤34
              · exact FastProof143_34.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof143_35.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
  · by_cases HB52 : a≤52
    · by_cases HB43 : a≤43
      · by_cases HB39 : a≤39
        · by_cases HB37 : a≤37
          · by_cases HB36 : a≤36
            · exact FastProof143_36.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof143_37.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB38 : a≤38
            · exact FastProof143_38.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof143_39.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB41 : a≤41
          · by_cases HB40 : a≤40
            · exact FastProof143_40.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof143_41.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB42 : a≤42
            · exact FastProof143_42.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof143_43.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB47 : a≤47
        · by_cases HB45 : a≤45
          · by_cases HB44 : a≤44
            · exact FastProof143_44.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof143_45.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB46 : a≤46
            · exact FastProof143_46.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof143_47.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB49 : a≤49
          · by_cases HB48 : a≤48
            · exact FastProof143_48.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof143_49.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB50 : a≤50
            · exact FastProof143_50.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB51 : a≤51
              · exact FastProof143_51.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof143_52.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
    · by_cases HB61 : a≤61
      · by_cases HB56 : a≤56
        · by_cases HB54 : a≤54
          · by_cases HB53 : a≤53
            · exact FastProof143_53.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof143_54.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB55 : a≤55
            · exact FastProof143_55.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof143_56.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB58 : a≤58
          · by_cases HB57 : a≤57
            · exact FastProof143_57.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof143_58.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB59 : a≤59
            · exact FastProof143_59.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB60 : a≤60
              · exact FastProof143_60.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof143_61.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB65 : a≤65
        · by_cases HB63 : a≤63
          · by_cases HB62 : a≤62
            · exact FastProof143_62.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof143_63.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB64 : a≤64
            · exact FastProof143_64.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof143_65.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB67 : a≤67
          · by_cases HB66 : a≤66
            · exact FastProof143_66.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof143_67.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB68 : a≤68
            · exact FastProof143_68.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB69 : a≤69
              · exact FastProof143_69.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof143_70.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
end A359009.FastOrder143
