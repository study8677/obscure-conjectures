import CanonicalRowReplay
import PhaseBracket3

namespace A359009.Vertices13
open Lean.Grind Std A401089 ComplexPair OrderedRing OrderedCircle SupportFourier
open FixedIntervalRecovery FixedPairReplay PhasePowersReplay CoordinateTape CanonicalRowReplay
set_option maxRecDepth 16384
def s : Int := 281474976710656
def q : Int := 562949953421312
def half : Int := 79228162514264337593543950336
def reBox : Box := ⟨PhaseBracket3.lower13,PhaseBracket3.upper13⟩
def imBox : Box := ⟨(37921080684767505861239151101),(37921080684767505861239151108)⟩
def G : Vec := (reBox,imBox)
def boxes : Array Vec := #[
  (⟨(281474976710656),(281474976710656)⟩,⟨(0),(0)⟩),
  (⟨(249233714199047),(249233714199048)⟩,⟨(130807944027921),(130807944027922)⟩),
  (⟨(159896011356296),(159896011356297)⟩,⟨(231649364485662),(231649364485663)⟩),
  (⟨(33928059267646),(33928059267647)⟩,⟨(279422707217211),(279422707217212)⟩),
  (⟨(-99812402321783),(-99812402321782)⟩,⟨(263183675133962),(263183675133963)⟩),
  (⟨(-210687045409137),(-210687045409136)⟩,⟨(186652434784636),(186652434784637)⟩),
  (⟨(-273295825447401),(-273295825447400)⟩,⟨(67361371031835),(67361371031836)⟩),
  (⟨(-273295825447401),(-273295825447400)⟩,⟨(-67361371031836),(-67361371031835)⟩),
  (⟨(-210687045409137),(-210687045409136)⟩,⟨(-186652434784637),(-186652434784636)⟩),
  (⟨(-99812402321783),(-99812402321782)⟩,⟨(-263183675133963),(-263183675133962)⟩),
  (⟨(33928059267646),(33928059267647)⟩,⟨(-279422707217212),(-279422707217211)⟩),
  (⟨(159896011356296),(159896011356297)⟩,⟨(-231649364485663),(-231649364485662)⟩),
  (⟨(249233714199047),(249233714199048)⟩,⟨(-130807944027922),(-130807944027921)⟩)]
theorem certified : (vertices s q G 13).toArray=boxes := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem supports (P : Int → R×R) (O : P 0=(1,0))
    (A : ∀ i j,P (i+j)=cmul (P i) (P j))
    (U : normSq (P 1).1 (P 1).2=1) (Z : (P 13).2=0)
    (H : ∀ i : Int,0<i→i<13→0<(P i).2) :
    ∀ i<13,Covers s (boxAt boxes i) (asPoint (P (2*(i:Int)))) := by
  have J : Covers (s*q) G (asPoint (P 1)) := half_angle_seed P A 13 (by decide) U Z H
    half (by decide) reBox imBox PhaseBracket3.checked13.1 PhaseBracket3.checked13.2
    (by decide) (by decide) (by decide) (by decide)
  exact covers_array (by decide) (by decide) P O A G J boxes 13 certified

end A359009.Vertices13
