import CapFast235_0
import CapFast235_12
import CapFastThin235_24
import CapFastThin235_27
import CapFastThin235_30
import CapFastThin235_33
import CapFastThin235_36
import CapFastThin235_39
import CapFastThin235_42
import CapFastThin235_45
import CapFastThin235_48
import CapFastThin235_51
import CapFastThin235_54
import CapFastThin235_57
import CapFastThin235_60
import CapFastThin235_63
import CapFastThin235_66
import CapFastThin235_69
import CapFastThin235_72
import CapFastThin235_75
import CapFastThin235_78
import CapFastThin235_81
import CapFastThin235_84
import CapFastThin235_87
import CapFastThin235_90
import CapFastThin235_93
import CapFastThin235_96
import CapFastThin235_99
import CapFastThin235_102
import CapFastThin235_105
import CapFast235_108
import CapFast235_120
import CapFast235_132
import CapFast235_144
import CapFastThin235_156
import CapFastThin235_159
import CapFastThin235_162
import CapFastThin235_165
import CapFast235_168
import CapFast235_180
import CapFast235_192
import CapFast235_204
import CapFast235_216
import CapFast235_228
namespace A359009.CapMixed235Fast
open Lean.Grind Std A401089 ComplexPair OrderedRing OrderedCircle SupportFourier
open A359009.RadicalPower PhasePowersReplay FixedPairReplay CanonicalRowReplay CapRunFast Vertices235

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certificate {P : Nat→ComplexPair R} (M : ∀ i<235,Covers s (boxAt boxes i) (P i))
    (p : ComplexPair R) (I : residual (P 0) (P 2) p≤0) (O : 0≤residual (P 18) (P 140) p)
    (i j : Nat) (G : i<j) (N : j<235)
    (e : (i,j)≠(0,2)) (f : (i,j)≠(18,140)) : residual (P i) (P j) p≠0 := by
  by_cases K0 : i≤11
  · exact CapFast235_0.safe M p I O i j (by omega) K0 G N e f
  by_cases K12 : i≤23
  · exact CapFast235_12.safe M p I O i j (by omega) K12 G N e f
  by_cases K24 : i≤26
  · exact CapFastThin235_24.safe M p I O i j (by omega) K24 G N e f
  by_cases K27 : i≤29
  · exact CapFastThin235_27.safe M p I O i j (by omega) K27 G N e f
  by_cases K30 : i≤32
  · exact CapFastThin235_30.safe M p I O i j (by omega) K30 G N e f
  by_cases K33 : i≤35
  · exact CapFastThin235_33.safe M p I O i j (by omega) K33 G N e f
  by_cases K36 : i≤38
  · exact CapFastThin235_36.safe M p I O i j (by omega) K36 G N e f
  by_cases K39 : i≤41
  · exact CapFastThin235_39.safe M p I O i j (by omega) K39 G N e f
  by_cases K42 : i≤44
  · exact CapFastThin235_42.safe M p I O i j (by omega) K42 G N e f
  by_cases K45 : i≤47
  · exact CapFastThin235_45.safe M p I O i j (by omega) K45 G N e f
  by_cases K48 : i≤50
  · exact CapFastThin235_48.safe M p I O i j (by omega) K48 G N e f
  by_cases K51 : i≤53
  · exact CapFastThin235_51.safe M p I O i j (by omega) K51 G N e f
  by_cases K54 : i≤56
  · exact CapFastThin235_54.safe M p I O i j (by omega) K54 G N e f
  by_cases K57 : i≤59
  · exact CapFastThin235_57.safe M p I O i j (by omega) K57 G N e f
  by_cases K60 : i≤62
  · exact CapFastThin235_60.safe M p I O i j (by omega) K60 G N e f
  by_cases K63 : i≤65
  · exact CapFastThin235_63.safe M p I O i j (by omega) K63 G N e f
  by_cases K66 : i≤68
  · exact CapFastThin235_66.safe M p I O i j (by omega) K66 G N e f
  by_cases K69 : i≤71
  · exact CapFastThin235_69.safe M p I O i j (by omega) K69 G N e f
  by_cases K72 : i≤74
  · exact CapFastThin235_72.safe M p I O i j (by omega) K72 G N e f
  by_cases K75 : i≤77
  · exact CapFastThin235_75.safe M p I O i j (by omega) K75 G N e f
  by_cases K78 : i≤80
  · exact CapFastThin235_78.safe M p I O i j (by omega) K78 G N e f
  by_cases K81 : i≤83
  · exact CapFastThin235_81.safe M p I O i j (by omega) K81 G N e f
  by_cases K84 : i≤86
  · exact CapFastThin235_84.safe M p I O i j (by omega) K84 G N e f
  by_cases K87 : i≤89
  · exact CapFastThin235_87.safe M p I O i j (by omega) K87 G N e f
  by_cases K90 : i≤92
  · exact CapFastThin235_90.safe M p I O i j (by omega) K90 G N e f
  by_cases K93 : i≤95
  · exact CapFastThin235_93.safe M p I O i j (by omega) K93 G N e f
  by_cases K96 : i≤98
  · exact CapFastThin235_96.safe M p I O i j (by omega) K96 G N e f
  by_cases K99 : i≤101
  · exact CapFastThin235_99.safe M p I O i j (by omega) K99 G N e f
  by_cases K102 : i≤104
  · exact CapFastThin235_102.safe M p I O i j (by omega) K102 G N e f
  by_cases K105 : i≤107
  · exact CapFastThin235_105.safe M p I O i j (by omega) K105 G N e f
  by_cases K108 : i≤119
  · exact CapFast235_108.safe M p I O i j (by omega) K108 G N e f
  by_cases K120 : i≤131
  · exact CapFast235_120.safe M p I O i j (by omega) K120 G N e f
  by_cases K132 : i≤143
  · exact CapFast235_132.safe M p I O i j (by omega) K132 G N e f
  by_cases K144 : i≤155
  · exact CapFast235_144.safe M p I O i j (by omega) K144 G N e f
  by_cases K156 : i≤158
  · exact CapFastThin235_156.safe M p I O i j (by omega) K156 G N e f
  by_cases K159 : i≤161
  · exact CapFastThin235_159.safe M p I O i j (by omega) K159 G N e f
  by_cases K162 : i≤164
  · exact CapFastThin235_162.safe M p I O i j (by omega) K162 G N e f
  by_cases K165 : i≤167
  · exact CapFastThin235_165.safe M p I O i j (by omega) K165 G N e f
  by_cases K168 : i≤179
  · exact CapFast235_168.safe M p I O i j (by omega) K168 G N e f
  by_cases K180 : i≤191
  · exact CapFast235_180.safe M p I O i j (by omega) K180 G N e f
  by_cases K192 : i≤203
  · exact CapFast235_192.safe M p I O i j (by omega) K192 G N e f
  by_cases K204 : i≤215
  · exact CapFast235_204.safe M p I O i j (by omega) K204 G N e f
  by_cases K216 : i≤227
  · exact CapFast235_216.safe M p I O i j (by omega) K216 G N e f
  by_cases K228 : i≤234
  · exact CapFast235_228.safe M p I O i j (by omega) K228 G N e f
  omega

theorem actual_no_third_circle (P : Int→R×R) (O : P 0=(1,0))
    (A : ∀ i j,P (i+j)=cmul (P i) (P j))
    (U : normSq (P 1).1 (P 1).2=1) (Z : (P 235).2=0)
    (H : ∀ i : Int,0<i→i<235→0<(P i).2) (p : ComplexPair R)
    (Is : residual (asPoint (P 0)) (asPoint (P 4)) p≤0)
    (Os : 0≤residual (asPoint (P 36)) (asPoint (P 280)) p)
    (i j : Nat) (G : i<j) (N : j<235)
    (e : (i,j)≠(0,2)) (f : (i,j)≠(18,140)) :
    residual (asPoint (P (2*(i:Int)))) (asPoint (P (2*(j:Int)))) p≠0 :=
  certificate (supports P O A U Z H) p Is Os i j G N e f

end A359009.CapMixed235Fast
