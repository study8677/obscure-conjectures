import CanonicalRowReplay
import PhaseBracket3

namespace A359009.Vertices5
open Lean.Grind Std A401089 ComplexPair OrderedRing OrderedCircle SupportFourier
open FixedIntervalRecovery FixedPairReplay PhasePowersReplay CoordinateTape CanonicalRowReplay
set_option maxRecDepth 16384
def s : Int := 281474976710656
def q : Int := 562949953421312
def half : Int := 79228162514264337593543950336
def reBox : Box := ⟨PhaseBracket3.lower5,PhaseBracket3.upper5⟩
def imBox : Box := ⟨(93138290984231851751735930321),(93138290984231851751735930325)⟩
def G : Vec := (reBox,imBox)
def boxes : Array Vec := #[
  (⟨(281474976710656),(281474976710656)⟩,⟨(0),(0)⟩),
  (⟨(86980551294885),(86980551294886)⟩,⟨(267698610774695),(267698610774696)⟩),
  (⟨(-227718039650214),(-227718039650213)⟩,⟨(165446840199890),(165446840199891)⟩),
  (⟨(-227718039650214),(-227718039650213)⟩,⟨(-165446840199891),(-165446840199890)⟩),
  (⟨(86980551294885),(86980551294886)⟩,⟨(-267698610774696),(-267698610774695)⟩)]
theorem certified : (vertices s q G 5).toArray=boxes := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem supports (P : Int → R×R) (O : P 0=(1,0))
    (A : ∀ i j,P (i+j)=cmul (P i) (P j))
    (U : normSq (P 1).1 (P 1).2=1) (Z : (P 5).2=0)
    (H : ∀ i : Int,0<i→i<5→0<(P i).2) :
    ∀ i<5,Covers s (boxAt boxes i) (asPoint (P (2*(i:Int)))) := by
  have J : Covers (s*q) G (asPoint (P 1)) := half_angle_seed P A 5 (by decide) U Z H
    half (by decide) reBox imBox PhaseBracket3.checked5.1 PhaseBracket3.checked5.2
    (by decide) (by decide) (by decide) (by decide)
  exact covers_array (by decide) (by decide) P O A G J boxes 5 certified

end A359009.Vertices5
