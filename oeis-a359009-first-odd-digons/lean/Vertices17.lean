import CanonicalRowReplay
import PhaseBracket3

namespace A359009.Vertices17
open Lean.Grind Std A401089 ComplexPair OrderedRing OrderedCircle SupportFourier
open FixedIntervalRecovery FixedPairReplay PhasePowersReplay CoordinateTape CanonicalRowReplay
set_option maxRecDepth 16384
def s : Int := 281474976710656
def q : Int := 562949953421312
def half : Int := 79228162514264337593543950336
def reBox : Box := ⟨PhaseBracket3.lower17,PhaseBracket3.upper17⟩
def imBox : Box := ⟨(29116273318977889154885244910),(29116273318977889154885244919)⟩
def G : Vec := (reBox,imBox)
def boxes : Array Vec := #[
  (⟨(281474976710656),(281474976710656)⟩,⟨(0),(0)⟩),
  (⟨(262467599054924),(262467599054925)⟩,⟨(101680489576947),(101680489576948)⟩),
  (⟨(208012517763652),(208012517763653)⟩,⟨(189628465605485),(189628465605486)⟩),
  (⟨(125464193311247),(125464193311248)⟩,⟨(251966066586400),(251966066586401)⟩),
  (⟨(25971234331063),(25971234331064)⟩,⟨(280274254082649),(280274254082650)⟩),
  (⟨(-77029283757109),(-77029283757108)⟩,⟨(270729850511780),(270729850511781)⟩),
  (⟨(-169626570239886),(-169626570239885)⟩,⟨(224621880463407),(224621880463408)⟩),
  (⟨(-239314848478494),(-239314848478493)⟩,⟨(148177480785643),(148177480785644)⟩),
  (⟨(-276682330340728),(-276682330340727)⟩,⟨(51720891248013),(51720891248014)⟩),
  (⟨(-276682330340728),(-276682330340727)⟩,⟨(-51720891248014),(-51720891248013)⟩),
  (⟨(-239314848478494),(-239314848478493)⟩,⟨(-148177480785644),(-148177480785643)⟩),
  (⟨(-169626570239886),(-169626570239885)⟩,⟨(-224621880463408),(-224621880463407)⟩),
  (⟨(-77029283757109),(-77029283757108)⟩,⟨(-270729850511781),(-270729850511780)⟩),
  (⟨(25971234331063),(25971234331064)⟩,⟨(-280274254082650),(-280274254082649)⟩),
  (⟨(125464193311247),(125464193311248)⟩,⟨(-251966066586401),(-251966066586400)⟩),
  (⟨(208012517763652),(208012517763653)⟩,⟨(-189628465605486),(-189628465605485)⟩),
  (⟨(262467599054924),(262467599054925)⟩,⟨(-101680489576948),(-101680489576947)⟩)]
theorem certified : (vertices s q G 17).toArray=boxes := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem supports (P : Int → R×R) (O : P 0=(1,0))
    (A : ∀ i j,P (i+j)=cmul (P i) (P j))
    (U : normSq (P 1).1 (P 1).2=1) (Z : (P 17).2=0)
    (H : ∀ i : Int,0<i→i<17→0<(P i).2) :
    ∀ i<17,Covers s (boxAt boxes i) (asPoint (P (2*(i:Int)))) := by
  have J : Covers (s*q) G (asPoint (P 1)) := half_angle_seed P A 17 (by decide) U Z H
    half (by decide) reBox imBox PhaseBracket3.checked17.1 PhaseBracket3.checked17.2
    (by decide) (by decide) (by decide) (by decide)
  exact covers_array (by decide) (by decide) P O A G J boxes 17 certified

end A359009.Vertices17
