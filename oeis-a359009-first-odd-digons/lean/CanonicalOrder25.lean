import Vertices25
import Canon25_1
import Canon25_9
import Canon25_17

namespace A359009.CanonicalOrder25
open Lean.Grind Std A401089 ComplexPair OrderedRing OrderedCircle SupportFourier
open PhasePowersReplay FixedIntervalRecovery FixedPairReplay CanonicalRowReplay Vertices25

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem all_canonical (P : Int→R×R) (O : P 0=(1,0))
    (A : ∀ i j,P (i+j)=cmul (P i) (P j))
    (U : normSq (P 1).1 (P 1).2=1) (Z : (P 25).2=0)
    (H : ∀ i : Int,0<i→i<25→0<(P i).2)
    (a b c : Nat) (La : 0<a) (ab : a<b) (bc : b<c) (cn : c<25) :
    CutOrSingle 25 (fun i=>asPoint (P (2*(i:Int)))) a b c := by
  have V := supports P O A U Z H
  by_cases K1 : a≤8
  · exact Canon25_1.safe _ V a b c (by omega) K1 ab bc cn
  by_cases K9 : a≤16
  · exact Canon25_9.safe _ V a b c (by omega) K9 ab bc cn
  by_cases K17 : a≤22
  · exact Canon25_17.safe _ V a b c (by omega) K17 ab bc cn
  omega

end A359009.CanonicalOrder25
