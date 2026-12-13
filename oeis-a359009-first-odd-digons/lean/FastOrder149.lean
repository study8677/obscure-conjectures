import FastProof149_1
import FastProof149_2
import FastProof149_3
import FastProof149_4
import FastProof149_5
import FastProof149_6
import FastProof149_7
import FastProof149_8
import FastProof149_9
import FastProof149_10
import FastProof149_11
import FastProof149_12
import FastProof149_13
import FastProof149_14
import FastProof149_15
import FastProof149_16
import FastProof149_17
import FastProof149_18
import FastProof149_19
import FastProof149_20
import FastProof149_21
import FastProof149_22
import FastProof149_23
import FastProof149_24
import FastProof149_25
import FastProof149_26
import FastProof149_27
import FastProof149_28
import FastProof149_29
import FastProof149_30
import FastProof149_31
import FastProof149_32
import FastProof149_33
import FastProof149_34
import FastProof149_35
import FastProof149_36
import FastProof149_37
import FastProof149_38
import FastProof149_39
import FastProof149_40
import FastProof149_41
import FastProof149_42
import FastProof149_43
import FastProof149_44
import FastProof149_45
import FastProof149_46
import FastProof149_47
import FastProof149_48
import FastProof149_49
import FastProof149_50
import FastProof149_51
import FastProof149_52
import FastProof149_53
import FastProof149_54
import FastProof149_55
import FastProof149_56
import FastProof149_57
import FastProof149_58
import FastProof149_59
import FastProof149_60
import FastProof149_61
import FastProof149_62
import FastProof149_63
import FastProof149_64
import FastProof149_65
import FastProof149_66
import FastProof149_67
import FastProof149_68
import FastProof149_69
import FastProof149_70
import FastProof149_71
import FastProof149_72
import FastProof149_73

namespace A359009.FastOrder149
open Lean.Grind Std A401089 ComplexPair OrderedRing OrderedCircle SupportFourier
open PhasePowersReplay FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay Vertices149 FastTree149
set_option maxHeartbeats 2000000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem all_reduced (P : Int→R×R) (O : P 0=(1,0))
    (A : ∀ i j,P (i+j)=cmul (P i) (P j))
    (U : normSq (P 1).1 (P 1).2=1) (Z : (P 149).2=0)
    (H : ∀ i : Int,0<i→i<149→0<(P i).2)
    (a b c : Nat) (La : 0<a) (ab : a<b) (bc : b<c) (cn : c<149)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 149 a b) :
    special a b c=true∨CutOrSingle 149 (fun i=>asPoint (P (2*(i:Int)))) a b c := by
  have V := supports P O A U Z H
  unfold firstLabel at lc
  unfold pastLabel at uc
  have HA : a≤73 := by omega
  by_cases HB36 : a≤36
  · by_cases HB18 : a≤18
    · by_cases HB9 : a≤9
      · by_cases HB4 : a≤4
        · by_cases HB2 : a≤2
          · by_cases HB1 : a≤1
            · exact FastProof149_1.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof149_2.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB3 : a≤3
            · exact FastProof149_3.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof149_4.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB6 : a≤6
          · by_cases HB5 : a≤5
            · exact FastProof149_5.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof149_6.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB7 : a≤7
            · exact FastProof149_7.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB8 : a≤8
              · exact FastProof149_8.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof149_9.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB13 : a≤13
        · by_cases HB11 : a≤11
          · by_cases HB10 : a≤10
            · exact FastProof149_10.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof149_11.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB12 : a≤12
            · exact FastProof149_12.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof149_13.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB15 : a≤15
          · by_cases HB14 : a≤14
            · exact FastProof149_14.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof149_15.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB16 : a≤16
            · exact FastProof149_16.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB17 : a≤17
              · exact FastProof149_17.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof149_18.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
    · by_cases HB27 : a≤27
      · by_cases HB22 : a≤22
        · by_cases HB20 : a≤20
          · by_cases HB19 : a≤19
            · exact FastProof149_19.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof149_20.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB21 : a≤21
            · exact FastProof149_21.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof149_22.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB24 : a≤24
          · by_cases HB23 : a≤23
            · exact FastProof149_23.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof149_24.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB25 : a≤25
            · exact FastProof149_25.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB26 : a≤26
              · exact FastProof149_26.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof149_27.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB31 : a≤31
        · by_cases HB29 : a≤29
          · by_cases HB28 : a≤28
            · exact FastProof149_28.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof149_29.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB30 : a≤30
            · exact FastProof149_30.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof149_31.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB33 : a≤33
          · by_cases HB32 : a≤32
            · exact FastProof149_32.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof149_33.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB34 : a≤34
            · exact FastProof149_34.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB35 : a≤35
              · exact FastProof149_35.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof149_36.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
  · by_cases HB54 : a≤54
    · by_cases HB45 : a≤45
      · by_cases HB40 : a≤40
        · by_cases HB38 : a≤38
          · by_cases HB37 : a≤37
            · exact FastProof149_37.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof149_38.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB39 : a≤39
            · exact FastProof149_39.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof149_40.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB42 : a≤42
          · by_cases HB41 : a≤41
            · exact FastProof149_41.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof149_42.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB43 : a≤43
            · exact FastProof149_43.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB44 : a≤44
              · exact FastProof149_44.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof149_45.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB49 : a≤49
        · by_cases HB47 : a≤47
          · by_cases HB46 : a≤46
            · exact FastProof149_46.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof149_47.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB48 : a≤48
            · exact FastProof149_48.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof149_49.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB51 : a≤51
          · by_cases HB50 : a≤50
            · exact FastProof149_50.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof149_51.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB52 : a≤52
            · exact FastProof149_52.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB53 : a≤53
              · exact FastProof149_53.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof149_54.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
    · by_cases HB63 : a≤63
      · by_cases HB58 : a≤58
        · by_cases HB56 : a≤56
          · by_cases HB55 : a≤55
            · exact FastProof149_55.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof149_56.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB57 : a≤57
            · exact FastProof149_57.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof149_58.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB60 : a≤60
          · by_cases HB59 : a≤59
            · exact FastProof149_59.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof149_60.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB61 : a≤61
            · exact FastProof149_61.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB62 : a≤62
              · exact FastProof149_62.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof149_63.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB68 : a≤68
        · by_cases HB65 : a≤65
          · by_cases HB64 : a≤64
            · exact FastProof149_64.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof149_65.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB66 : a≤66
            · exact FastProof149_66.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB67 : a≤67
              · exact FastProof149_67.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof149_68.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB70 : a≤70
          · by_cases HB69 : a≤69
            · exact FastProof149_69.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof149_70.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB71 : a≤71
            · exact FastProof149_71.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB72 : a≤72
              · exact FastProof149_72.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof149_73.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
end A359009.FastOrder149
