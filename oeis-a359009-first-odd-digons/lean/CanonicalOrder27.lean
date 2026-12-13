import Vertices27
import Canon27_1
import Canon27_8
import Canon27_15
import Canon27_22

namespace A359009.CanonicalOrder27
open Lean.Grind Std A401089 ComplexPair OrderedRing OrderedCircle SupportFourier
open PhasePowersReplay FixedIntervalRecovery FixedPairReplay CanonicalRowReplay Vertices27

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem all_canonical (P : Int→R×R) (O : P 0=(1,0))
    (A : ∀ i j,P (i+j)=cmul (P i) (P j))
    (U : normSq (P 1).1 (P 1).2=1) (Z : (P 27).2=0)
    (H : ∀ i : Int,0<i→i<27→0<(P i).2)
    (a b c : Nat) (La : 0<a) (ab : a<b) (bc : b<c) (cn : c<27) :
    CutOrSingle 27 (fun i=>asPoint (P (2*(i:Int)))) a b c := by
  have V := supports P O A U Z H
  by_cases K1 : a≤7
  · exact Canon27_1.safe _ V a b c (by omega) K1 ab bc cn
  by_cases K8 : a≤14
  · exact Canon27_8.safe _ V a b c (by omega) K8 ab bc cn
  by_cases K15 : a≤21
  · exact Canon27_15.safe _ V a b c (by omega) K15 ab bc cn
  by_cases K22 : a≤24
  · exact Canon27_22.safe _ V a b c (by omega) K22 ab bc cn
  omega

end A359009.CanonicalOrder27
