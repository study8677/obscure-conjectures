import FastProof151_1
import FastProof151_2
import FastProof151_3
import FastProof151_4
import FastProof151_5
import FastProof151_6
import FastProof151_7
import FastProof151_8
import FastProof151_9
import FastProof151_10
import FastProof151_11
import FastProof151_12
import FastProof151_13
import FastProof151_14
import FastProof151_15
import FastProof151_16
import FastProof151_17
import FastProof151_18
import FastProof151_19
import FastProof151_20
import FastProof151_21
import FastProof151_22
import FastProof151_23
import FastProof151_24
import FastProof151_25
import FastProof151_26
import FastProof151_27
import FastProof151_28
import FastProof151_29
import FastProof151_30
import FastProof151_31
import FastProof151_32
import FastProof151_33
import FastProof151_34
import FastProof151_35
import FastProof151_36
import FastProof151_37
import FastProof151_38
import FastProof151_39
import FastProof151_40
import FastProof151_41
import FastProof151_42
import FastProof151_43
import FastProof151_44
import FastProof151_45
import FastProof151_46
import FastProof151_47
import FastProof151_48
import FastProof151_49
import FastProof151_50
import FastProof151_51
import FastProof151_52
import FastProof151_53
import FastProof151_54
import FastProof151_55
import FastProof151_56
import FastProof151_57
import FastProof151_58
import FastProof151_59
import FastProof151_60
import FastProof151_61
import FastProof151_62
import FastProof151_63
import FastProof151_64
import FastProof151_65
import FastProof151_66
import FastProof151_67
import FastProof151_68
import FastProof151_69
import FastProof151_70
import FastProof151_71
import FastProof151_72
import FastProof151_73
import FastProof151_74

namespace A359009.FastOrder151
open Lean.Grind Std A401089 ComplexPair OrderedRing OrderedCircle SupportFourier
open PhasePowersReplay FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay Vertices151 FastTree151
set_option maxHeartbeats 2000000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem all_reduced (P : Int→R×R) (O : P 0=(1,0))
    (A : ∀ i j,P (i+j)=cmul (P i) (P j))
    (U : normSq (P 1).1 (P 1).2=1) (Z : (P 151).2=0)
    (H : ∀ i : Int,0<i→i<151→0<(P i).2)
    (a b c : Nat) (La : 0<a) (ab : a<b) (bc : b<c) (cn : c<151)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 151 a b) :
    special a b c=true∨CutOrSingle 151 (fun i=>asPoint (P (2*(i:Int)))) a b c := by
  have V := supports P O A U Z H
  unfold firstLabel at lc
  unfold pastLabel at uc
  have HA : a≤74 := by omega
  by_cases HB37 : a≤37
  · by_cases HB18 : a≤18
    · by_cases HB9 : a≤9
      · by_cases HB4 : a≤4
        · by_cases HB2 : a≤2
          · by_cases HB1 : a≤1
            · exact FastProof151_1.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof151_2.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB3 : a≤3
            · exact FastProof151_3.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof151_4.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB6 : a≤6
          · by_cases HB5 : a≤5
            · exact FastProof151_5.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof151_6.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB7 : a≤7
            · exact FastProof151_7.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB8 : a≤8
              · exact FastProof151_8.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof151_9.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB13 : a≤13
        · by_cases HB11 : a≤11
          · by_cases HB10 : a≤10
            · exact FastProof151_10.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof151_11.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB12 : a≤12
            · exact FastProof151_12.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof151_13.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB15 : a≤15
          · by_cases HB14 : a≤14
            · exact FastProof151_14.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof151_15.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB16 : a≤16
            · exact FastProof151_16.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB17 : a≤17
              · exact FastProof151_17.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof151_18.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
    · by_cases HB27 : a≤27
      · by_cases HB22 : a≤22
        · by_cases HB20 : a≤20
          · by_cases HB19 : a≤19
            · exact FastProof151_19.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof151_20.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB21 : a≤21
            · exact FastProof151_21.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof151_22.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB24 : a≤24
          · by_cases HB23 : a≤23
            · exact FastProof151_23.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof151_24.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB25 : a≤25
            · exact FastProof151_25.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB26 : a≤26
              · exact FastProof151_26.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof151_27.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB32 : a≤32
        · by_cases HB29 : a≤29
          · by_cases HB28 : a≤28
            · exact FastProof151_28.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof151_29.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB30 : a≤30
            · exact FastProof151_30.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB31 : a≤31
              · exact FastProof151_31.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof151_32.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB34 : a≤34
          · by_cases HB33 : a≤33
            · exact FastProof151_33.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof151_34.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB35 : a≤35
            · exact FastProof151_35.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB36 : a≤36
              · exact FastProof151_36.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof151_37.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
  · by_cases HB55 : a≤55
    · by_cases HB46 : a≤46
      · by_cases HB41 : a≤41
        · by_cases HB39 : a≤39
          · by_cases HB38 : a≤38
            · exact FastProof151_38.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof151_39.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB40 : a≤40
            · exact FastProof151_40.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof151_41.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB43 : a≤43
          · by_cases HB42 : a≤42
            · exact FastProof151_42.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof151_43.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB44 : a≤44
            · exact FastProof151_44.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB45 : a≤45
              · exact FastProof151_45.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof151_46.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB50 : a≤50
        · by_cases HB48 : a≤48
          · by_cases HB47 : a≤47
            · exact FastProof151_47.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof151_48.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB49 : a≤49
            · exact FastProof151_49.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof151_50.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB52 : a≤52
          · by_cases HB51 : a≤51
            · exact FastProof151_51.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof151_52.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB53 : a≤53
            · exact FastProof151_53.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB54 : a≤54
              · exact FastProof151_54.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof151_55.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
    · by_cases HB64 : a≤64
      · by_cases HB59 : a≤59
        · by_cases HB57 : a≤57
          · by_cases HB56 : a≤56
            · exact FastProof151_56.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof151_57.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB58 : a≤58
            · exact FastProof151_58.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof151_59.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB61 : a≤61
          · by_cases HB60 : a≤60
            · exact FastProof151_60.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof151_61.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB62 : a≤62
            · exact FastProof151_62.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB63 : a≤63
              · exact FastProof151_63.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof151_64.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB69 : a≤69
        · by_cases HB66 : a≤66
          · by_cases HB65 : a≤65
            · exact FastProof151_65.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof151_66.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB67 : a≤67
            · exact FastProof151_67.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB68 : a≤68
              · exact FastProof151_68.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof151_69.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB71 : a≤71
          · by_cases HB70 : a≤70
            · exact FastProof151_70.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof151_71.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB72 : a≤72
            · exact FastProof151_72.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB73 : a≤73
              · exact FastProof151_73.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof151_74.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
end A359009.FastOrder151
