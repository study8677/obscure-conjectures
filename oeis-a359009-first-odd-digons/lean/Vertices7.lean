import CanonicalRowReplay
import PhaseBracket3

namespace A359009.Vertices7
open Lean.Grind Std A401089 ComplexPair OrderedRing OrderedCircle SupportFourier
open FixedIntervalRecovery FixedPairReplay PhasePowersReplay CoordinateTape CanonicalRowReplay
set_option maxRecDepth 16384
def s : Int := 281474976710656
def q : Int := 562949953421312
def half : Int := 79228162514264337593543950336
def reBox : Box := ⟨PhaseBracket3.lower7,PhaseBracket3.upper7⟩
def imBox : Box := ⟨(68751622790205131006741501873),(68751622790205131006741501877)⟩
def G : Vec := (reBox,imBox)
def boxes : Array Vec := #[
  (⟨(281474976710656),(281474976710656)⟩,⟨(0),(0)⟩),
  (⟨(175496777457518),(175496777457519)⟩,⟨(220065998319346),(220065998319347)⟩),
  (⟨(-62634074702988),(-62634074702987)⟩,⟨(274417811375947),(274417811375948)⟩),
  (⟨(-253600191109860),(-253600191109859)⟩,⟨(122127415363247),(122127415363248)⟩),
  (⟨(-253600191109860),(-253600191109859)⟩,⟨(-122127415363248),(-122127415363247)⟩),
  (⟨(-62634074702988),(-62634074702987)⟩,⟨(-274417811375948),(-274417811375947)⟩),
  (⟨(175496777457518),(175496777457519)⟩,⟨(-220065998319347),(-220065998319346)⟩)]
theorem certified : (vertices s q G 7).toArray=boxes := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem supports (P : Int → R×R) (O : P 0=(1,0))
    (A : ∀ i j,P (i+j)=cmul (P i) (P j))
    (U : normSq (P 1).1 (P 1).2=1) (Z : (P 7).2=0)
    (H : ∀ i : Int,0<i→i<7→0<(P i).2) :
    ∀ i<7,Covers s (boxAt boxes i) (asPoint (P (2*(i:Int)))) := by
  have J : Covers (s*q) G (asPoint (P 1)) := half_angle_seed P A 7 (by decide) U Z H
    half (by decide) reBox imBox PhaseBracket3.checked7.1 PhaseBracket3.checked7.2
    (by decide) (by decide) (by decide) (by decide)
  exact covers_array (by decide) (by decide) P O A G J boxes 7 certified

end A359009.Vertices7
