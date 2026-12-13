import FastProof189_1
import FastProof189_2
import FastProof189_3
import FastProof189_4
import FastProof189_5
import FastProof189_6
import FastProof189_7
import FastProof189_8
import FastProof189_9
import FastProof189_10
import FastProof189_11
import FastProof189_12
import FastProof189_13
import FastProof189_14
import FastProof189_15
import FastProof189_16
import FastProof189_17
import FastProof189_18
import FastProof189_19
import FastProof189_20
import FastProof189_21
import FastProof189_22
import FastProof189_23
import FastProof189_24
import FastProof189_25
import FastProof189_26
import FastProof189_27
import FastProof189_28
import FastProof189_29
import FastProof189_30
import FastProof189_31
import FastProof189_32
import FastProof189_33
import FastProof189_34
import FastProof189_35
import FastProof189_36
import FastProof189_37
import FastProof189_38
import FastProof189_39
import FastProof189_40
import FastProof189_41
import FastProof189_42
import FastProof189_43
import FastProof189_44
import FastProof189_45
import FastProof189_46
import FastProof189_47
import FastProof189_48
import FastProof189_49
import FastProof189_50
import FastProof189_51
import FastProof189_52
import FastProof189_53
import FastProof189_54
import FastProof189_55
import FastProof189_56
import FastProof189_57
import FastProof189_58
import FastProof189_59
import FastProof189_60
import FastProof189_61
import FastProof189_62
import FastProof189_63
import FastProof189_64
import FastProof189_65
import FastProof189_66
import FastProof189_67
import FastProof189_68
import FastProof189_69
import FastProof189_70
import FastProof189_71
import FastProof189_72
import FastProof189_73
import FastProof189_74
import FastProof189_75
import FastProof189_76
import FastProof189_77
import FastProof189_78
import FastProof189_79
import FastProof189_80
import FastProof189_81
import FastProof189_82
import FastProof189_83
import FastProof189_84
import FastProof189_85
import FastProof189_86
import FastProof189_87
import FastProof189_88
import FastProof189_89
import FastProof189_90
import FastProof189_91
import FastProof189_92
import FastProof189_93

namespace A359009.FastOrder189
open Lean.Grind Std A401089 ComplexPair OrderedRing OrderedCircle SupportFourier
open PhasePowersReplay FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay Vertices189 FastTree189
set_option maxHeartbeats 2000000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem all_reduced (P : Int→R×R) (O : P 0=(1,0))
    (A : ∀ i j,P (i+j)=cmul (P i) (P j))
    (U : normSq (P 1).1 (P 1).2=1) (Z : (P 189).2=0)
    (H : ∀ i : Int,0<i→i<189→0<(P i).2)
    (a b c : Nat) (La : 0<a) (ab : a<b) (bc : b<c) (cn : c<189)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 189 a b) :
    special a b c=true∨CutOrSingle 189 (fun i=>asPoint (P (2*(i:Int)))) a b c := by
  have V := supports P O A U Z H
  unfold firstLabel at lc
  unfold pastLabel at uc
  have HA : a≤93 := by omega
  by_cases HB46 : a≤46
  · by_cases HB23 : a≤23
    · by_cases HB11 : a≤11
      · by_cases HB5 : a≤5
        · by_cases HB2 : a≤2
          · by_cases HB1 : a≤1
            · exact FastProof189_1.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof189_2.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB3 : a≤3
            · exact FastProof189_3.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB4 : a≤4
              · exact FastProof189_4.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof189_5.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB8 : a≤8
          · by_cases HB6 : a≤6
            · exact FastProof189_6.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB7 : a≤7
              · exact FastProof189_7.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof189_8.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB9 : a≤9
            · exact FastProof189_9.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB10 : a≤10
              · exact FastProof189_10.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof189_11.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB17 : a≤17
        · by_cases HB14 : a≤14
          · by_cases HB12 : a≤12
            · exact FastProof189_12.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB13 : a≤13
              · exact FastProof189_13.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof189_14.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB15 : a≤15
            · exact FastProof189_15.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB16 : a≤16
              · exact FastProof189_16.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof189_17.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB20 : a≤20
          · by_cases HB18 : a≤18
            · exact FastProof189_18.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB19 : a≤19
              · exact FastProof189_19.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof189_20.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB21 : a≤21
            · exact FastProof189_21.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB22 : a≤22
              · exact FastProof189_22.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof189_23.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
    · by_cases HB34 : a≤34
      · by_cases HB28 : a≤28
        · by_cases HB25 : a≤25
          · by_cases HB24 : a≤24
            · exact FastProof189_24.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof189_25.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB26 : a≤26
            · exact FastProof189_26.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB27 : a≤27
              · exact FastProof189_27.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof189_28.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB31 : a≤31
          · by_cases HB29 : a≤29
            · exact FastProof189_29.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB30 : a≤30
              · exact FastProof189_30.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof189_31.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB32 : a≤32
            · exact FastProof189_32.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB33 : a≤33
              · exact FastProof189_33.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof189_34.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB40 : a≤40
        · by_cases HB37 : a≤37
          · by_cases HB35 : a≤35
            · exact FastProof189_35.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB36 : a≤36
              · exact FastProof189_36.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof189_37.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB38 : a≤38
            · exact FastProof189_38.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB39 : a≤39
              · exact FastProof189_39.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof189_40.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB43 : a≤43
          · by_cases HB41 : a≤41
            · exact FastProof189_41.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB42 : a≤42
              · exact FastProof189_42.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof189_43.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB44 : a≤44
            · exact FastProof189_44.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB45 : a≤45
              · exact FastProof189_45.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof189_46.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
  · by_cases HB69 : a≤69
    · by_cases HB57 : a≤57
      · by_cases HB51 : a≤51
        · by_cases HB48 : a≤48
          · by_cases HB47 : a≤47
            · exact FastProof189_47.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof189_48.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB49 : a≤49
            · exact FastProof189_49.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB50 : a≤50
              · exact FastProof189_50.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof189_51.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB54 : a≤54
          · by_cases HB52 : a≤52
            · exact FastProof189_52.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB53 : a≤53
              · exact FastProof189_53.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof189_54.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB55 : a≤55
            · exact FastProof189_55.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB56 : a≤56
              · exact FastProof189_56.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof189_57.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB63 : a≤63
        · by_cases HB60 : a≤60
          · by_cases HB58 : a≤58
            · exact FastProof189_58.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB59 : a≤59
              · exact FastProof189_59.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof189_60.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB61 : a≤61
            · exact FastProof189_61.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB62 : a≤62
              · exact FastProof189_62.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof189_63.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB66 : a≤66
          · by_cases HB64 : a≤64
            · exact FastProof189_64.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB65 : a≤65
              · exact FastProof189_65.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof189_66.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB67 : a≤67
            · exact FastProof189_67.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB68 : a≤68
              · exact FastProof189_68.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof189_69.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
    · by_cases HB81 : a≤81
      · by_cases HB75 : a≤75
        · by_cases HB72 : a≤72
          · by_cases HB70 : a≤70
            · exact FastProof189_70.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB71 : a≤71
              · exact FastProof189_71.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof189_72.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB73 : a≤73
            · exact FastProof189_73.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB74 : a≤74
              · exact FastProof189_74.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof189_75.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB78 : a≤78
          · by_cases HB76 : a≤76
            · exact FastProof189_76.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB77 : a≤77
              · exact FastProof189_77.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof189_78.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB79 : a≤79
            · exact FastProof189_79.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB80 : a≤80
              · exact FastProof189_80.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof189_81.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB87 : a≤87
        · by_cases HB84 : a≤84
          · by_cases HB82 : a≤82
            · exact FastProof189_82.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB83 : a≤83
              · exact FastProof189_83.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof189_84.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB85 : a≤85
            · exact FastProof189_85.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB86 : a≤86
              · exact FastProof189_86.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof189_87.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB90 : a≤90
          · by_cases HB88 : a≤88
            · exact FastProof189_88.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB89 : a≤89
              · exact FastProof189_89.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof189_90.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB91 : a≤91
            · exact FastProof189_91.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB92 : a≤92
              · exact FastProof189_92.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof189_93.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
end A359009.FastOrder189
