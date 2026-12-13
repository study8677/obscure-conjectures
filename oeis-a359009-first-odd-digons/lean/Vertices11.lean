import CanonicalRowReplay
import PhaseBracket3

namespace A359009.Vertices11
open Lean.Grind Std A401089 ComplexPair OrderedRing OrderedCircle SupportFourier
open FixedIntervalRecovery FixedPairReplay PhasePowersReplay CoordinateTape CanonicalRowReplay
set_option maxRecDepth 16384
def s : Int := 281474976710656
def q : Int := 562949953421312
def half : Int := 79228162514264337593543950336
def reBox : Box := ⟨PhaseBracket3.lower11,PhaseBracket3.upper11⟩
def imBox : Box := ⟨(44642305597984014248969120395),(44642305597984014248969120400)⟩
def G : Vec := (reBox,imBox)
def boxes : Array Vec := #[
  (⟨(281474976710656),(281474976710656)⟩,⟨(0),(0)⟩),
  (⟨(236791818561413),(236791818561414)⟩,⟨(152176861502144),(152176861502145)⟩),
  (⟨(116928931109962),(116928931109963)⟩,⟨(256038644707680),(256038644707681)⟩),
  (⟨(-40058065788554),(-40058065788553)⟩,⟨(278609967301143),(278609967301144)⟩),
  (⟨(-184326909835973),(-184326909835972)⟩,⟨(212724593840453),(212724593840454)⟩),
  (⟨(-270073262402179),(-270073262402178)⟩,⟨(79300664875574),(79300664875575)⟩),
  (⟨(-270073262402179),(-270073262402178)⟩,⟨(-79300664875575),(-79300664875574)⟩),
  (⟨(-184326909835973),(-184326909835972)⟩,⟨(-212724593840454),(-212724593840453)⟩),
  (⟨(-40058065788554),(-40058065788553)⟩,⟨(-278609967301144),(-278609967301143)⟩),
  (⟨(116928931109962),(116928931109963)⟩,⟨(-256038644707681),(-256038644707680)⟩),
  (⟨(236791818561413),(236791818561414)⟩,⟨(-152176861502145),(-152176861502144)⟩)]
theorem certified : (vertices s q G 11).toArray=boxes := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem supports (P : Int → R×R) (O : P 0=(1,0))
    (A : ∀ i j,P (i+j)=cmul (P i) (P j))
    (U : normSq (P 1).1 (P 1).2=1) (Z : (P 11).2=0)
    (H : ∀ i : Int,0<i→i<11→0<(P i).2) :
    ∀ i<11,Covers s (boxAt boxes i) (asPoint (P (2*(i:Int)))) := by
  have J : Covers (s*q) G (asPoint (P 1)) := half_angle_seed P A 11 (by decide) U Z H
    half (by decide) reBox imBox PhaseBracket3.checked11.1 PhaseBracket3.checked11.2
    (by decide) (by decide) (by decide) (by decide)
  exact covers_array (by decide) (by decide) P O A G J boxes 11 certified

end A359009.Vertices11
