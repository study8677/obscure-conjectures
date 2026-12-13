import CanonicalRowReplay
import PhaseBracket3

namespace A359009.Vertices15
open Lean.Grind Std A401089 ComplexPair OrderedRing OrderedCircle SupportFourier
open FixedIntervalRecovery FixedPairReplay PhasePowersReplay CoordinateTape CanonicalRowReplay
set_option maxRecDepth 16384
def s : Int := 281474976710656
def q : Int := 562949953421312
def half : Int := 79228162514264337593543950336
def reBox : Box := ⟨PhaseBracket3.lower15,PhaseBracket3.upper15⟩
def imBox : Box := ⟨(32944922457449834386516335599),(32944922457449834386516335607)⟩
def G : Vec := (reBox,imBox)
def boxes : Array Vec := #[
  (⟨(281474976710656),(281474976710656)⟩,⟨(0),(0)⟩),
  (⟨(257140186414076),(257140186414077)⟩,⟨(114486187137131),(114486187137132)⟩),
  (⟨(188343521841246),(188343521841247)⟩,⟨(209176672443894),(209176672443895)⟩),
  (⟨(86980551294885),(86980551294886)⟩,⟨(267698610774695),(267698610774696)⟩),
  (⟨(-29422146763864),(-29422146763863)⟩,⟨(279933027337022),(279933027337023)⟩),
  (⟨(-140737488355329),(-140737488355327)⟩,⟨(243764480361061),(243764480361062)⟩),
  (⟨(-227718039650214),(-227718039650213)⟩,⟨(165446840199890),(165446840199891)⟩),
  (⟨(-275324073136132),(-275324073136131)⟩,⟨(58521938330801),(58521938330802)⟩),
  (⟨(-275324073136132),(-275324073136131)⟩,⟨(-58521938330802),(-58521938330801)⟩),
  (⟨(-227718039650214),(-227718039650213)⟩,⟨(-165446840199891),(-165446840199890)⟩),
  (⟨(-140737488355329),(-140737488355327)⟩,⟨(-243764480361062),(-243764480361061)⟩),
  (⟨(-29422146763864),(-29422146763863)⟩,⟨(-279933027337023),(-279933027337022)⟩),
  (⟨(86980551294885),(86980551294886)⟩,⟨(-267698610774696),(-267698610774695)⟩),
  (⟨(188343521841246),(188343521841247)⟩,⟨(-209176672443895),(-209176672443894)⟩),
  (⟨(257140186414076),(257140186414077)⟩,⟨(-114486187137132),(-114486187137131)⟩)]
theorem certified : (vertices s q G 15).toArray=boxes := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem supports (P : Int → R×R) (O : P 0=(1,0))
    (A : ∀ i j,P (i+j)=cmul (P i) (P j))
    (U : normSq (P 1).1 (P 1).2=1) (Z : (P 15).2=0)
    (H : ∀ i : Int,0<i→i<15→0<(P i).2) :
    ∀ i<15,Covers s (boxAt boxes i) (asPoint (P (2*(i:Int)))) := by
  have J : Covers (s*q) G (asPoint (P 1)) := half_angle_seed P A 15 (by decide) U Z H
    half (by decide) reBox imBox PhaseBracket3.checked15.1 PhaseBracket3.checked15.2
    (by decide) (by decide) (by decide) (by decide)
  exact covers_array (by decide) (by decide) P O A G J boxes 15 certified

end A359009.Vertices15
