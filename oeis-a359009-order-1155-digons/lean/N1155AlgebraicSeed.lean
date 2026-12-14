import N106AlgebraicSeed
import N1155StereographicBridge
namespace N1155
open Lean.Grind Lean.Grind.OrderedRing IntCap AwgnCompletion A359IVT
set_option maxRecDepth 1000000
attribute [local instance] Ring.intCast
local notation "R" => RatCompletion
abbrev imaged := N106.imaged

noncomputable def seedSign (t : R) : R :=
  ((imaged (denomT:R) t).cpow 1155).y

def seedSignInt (t : Int) : Int := (N106.powInt (N106.rawInt denomT t) 1155).2

set_option maxHeartbeats 0 in
theorem rawPolynomialSigns : seedSignInt lowerT < 0 ∧ 0 < seedSignInt upperT := by
  decide +kernel

theorem generic_imaged_y_cast (K t : Int) (n : Nat) :
    ((N106.powInt (N106.rawInt K t) n).2:R)=((imaged (K:R) (t:R)).cpow n).y := by
  exact congrArg Point.y ((N106.powInt_cast (N106.rawInt K t) n).trans
    (congrArg (fun a : Point R=>a.cpow n) (N106.rawInt_cast K t)))

theorem signInt_cast (t : Int) : (seedSignInt t:R) = seedSign (t:R) := by
  exact generic_imaged_y_cast denomT t 1155

theorem seedSign_cont : SeqContinuous seedSign := by
  intro p a h
  exact (N106.limits_cpow (fun i => imaged (denomT:R) (p i)) (imaged (denomT:R) a)
    (N106.imaged_x_limit _ _ _ h) (N106.imaged_y_limit _ _ _ h) 1155).2

theorem realSeedParameter :
    ∃ t : R, (lowerT:R) ≤ t ∧ t ≤ (upperT:R) ∧ ((imaged (denomT:R) t).cpow 1155).y=0 := by
  have ab := castLE (F:=R) lowerT upperT (by decide)
  have ha : (seedSignInt lowerT:R)<0 := neg_intCast_of_neg (seedSignInt lowerT) rawPolynomialSigns.1
  have hb : 0<(seedSignInt upperT:R) := pos_intCast_of_pos (seedSignInt upperT) rawPolynomialSigns.2
  rw [signInt_cast] at ha hb
  exact ivt seedSign _ _ seedSign_cont ab (by grind) (by grind)

#print axioms rawPolynomialSigns
#print axioms realSeedParameter
end N1155
