import Vertices21
import Canon21_1
import Canon21_13

namespace A359009.CanonicalOrder21
open Lean.Grind Std A401089 ComplexPair OrderedRing OrderedCircle SupportFourier
open PhasePowersReplay FixedIntervalRecovery FixedPairReplay CanonicalRowReplay Vertices21

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem all_canonical (P : Int→R×R) (O : P 0=(1,0))
    (A : ∀ i j,P (i+j)=cmul (P i) (P j))
    (U : normSq (P 1).1 (P 1).2=1) (Z : (P 21).2=0)
    (H : ∀ i : Int,0<i→i<21→0<(P i).2)
    (a b c : Nat) (La : 0<a) (ab : a<b) (bc : b<c) (cn : c<21) :
    CutOrSingle 21 (fun i=>asPoint (P (2*(i:Int)))) a b c := by
  have V := supports P O A U Z H
  by_cases K1 : a≤12
  · exact Canon21_1.safe _ V a b c (by omega) K1 ab bc cn
  by_cases K13 : a≤18
  · exact Canon21_13.safe _ V a b c (by omega) K13 ab bc cn
  omega

end A359009.CanonicalOrder21
