import CanonicalRowReplay
import PhaseBracket3

namespace A359009.Vertices9
open Lean.Grind Std A401089 ComplexPair OrderedRing OrderedCircle SupportFourier
open FixedIntervalRecovery FixedPairReplay PhasePowersReplay CoordinateTape CanonicalRowReplay
set_option maxRecDepth 16384
def s : Int := 281474976710656
def q : Int := 562949953421312
def half : Int := 79228162514264337593543950336
def reBox : Box := ⟨PhaseBracket3.lower9,PhaseBracket3.upper9⟩
def imBox : Box := ⟨(54195254997116127181953340919),(54195254997116127181953340924)⟩
def G : Vec := (reBox,imBox)
def boxes : Array Vec := #[
  (⟨(281474976710656),(281474976710656)⟩,⟨(0),(0)⟩),
  (⟨(215622341786241),(215622341786242)⟩,⟨(180928627466416),(180928627466417)⟩),
  (⟨(48877616764647),(48877616764648)⟩,⟨(277198739343584),(277198739343585)⟩),
  (⟨(-140737488355329),(-140737488355327)⟩,⟨(243764480361061),(243764480361062)⟩),
  (⟨(-264499958550889),(-264499958550888)⟩,⟨(96270111877167),(96270111877168)⟩),
  (⟨(-264499958550889),(-264499958550888)⟩,⟨(-96270111877168),(-96270111877167)⟩),
  (⟨(-140737488355329),(-140737488355327)⟩,⟨(-243764480361062),(-243764480361061)⟩),
  (⟨(48877616764647),(48877616764648)⟩,⟨(-277198739343585),(-277198739343584)⟩),
  (⟨(215622341786241),(215622341786242)⟩,⟨(-180928627466417),(-180928627466416)⟩)]
theorem certified : (vertices s q G 9).toArray=boxes := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem supports (P : Int → R×R) (O : P 0=(1,0))
    (A : ∀ i j,P (i+j)=cmul (P i) (P j))
    (U : normSq (P 1).1 (P 1).2=1) (Z : (P 9).2=0)
    (H : ∀ i : Int,0<i→i<9→0<(P i).2) :
    ∀ i<9,Covers s (boxAt boxes i) (asPoint (P (2*(i:Int)))) := by
  have J : Covers (s*q) G (asPoint (P 1)) := half_angle_seed P A 9 (by decide) U Z H
    half (by decide) reBox imBox PhaseBracket3.checked9.1 PhaseBracket3.checked9.2
    (by decide) (by decide) (by decide) (by decide)
  exact covers_array (by decide) (by decide) P O A G J boxes 9 certified

end A359009.Vertices9
