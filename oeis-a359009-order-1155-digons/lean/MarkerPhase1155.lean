import PhaseGeometry1155
import OddDualGridPhaseLight1155

namespace Recovery1155
open Lean.Grind Lean.Grind.OrderedRing IntCap AwgnCompletion A359Topology A359AllOrder
local notation "R" => RatCompletion
set_option maxRecDepth 1000000
set_option maxHeartbeats 2500000

theorem phase_start_zero1155 (P : Polygon 1155) : phaseValue P.gen 0=Point.one := by
  exact phase_even_1155 P 0

theorem phase_add_conj1155 (P : Polygon 1155) (j : Nat) (jb : j≤2310) :
    phaseValue P.gen (2310-j)=conj (phaseValue P.gen j) := by
  have T : turn (phaseValue P.gen j) (phaseValue P.gen (2310-j))=Point.one := by
    rw [←phase_add_1155,show j+(2310-j)=2310 by omega]
    exact (phase_even_1155 P 1155).trans P.period
  apply turn_injective _ (phase_unit_1155 P j)
  rw [T,dualPhaseTurnComm1155 (phaseValue P.gen j) (conj _),turn_conj_unit _ (phase_unit_1155 P j)]

theorem phase_dot_cross_1155 (P : Polygon 1155) (i j : Nat) (ij : i≤j) :
    (phaseValue P.gen i).dot (phaseValue P.gen j)=(phaseValue P.gen (j-i)).x ∧
    (phaseValue P.gen i).cross (phaseValue P.gen j)=(phaseValue P.gen (j-i)).y := by
  have m : i+(j-i)=j := by omega
  have Z := phase_add_1155 P i (j-i)
  rw [m] at Z
  rw [Z]
  have h := phase_unit_1155 P i
  simp only [turn,Point.cmul,Point.dot,Point.cross,Point.normSq] at h ⊢
  constructor <;> grind only

theorem actual_dual_grid_phase1155 (P : Polygon 1155) (a b : Fin 1155) (j : Fin 2310) :
    P.dualPhasePoint a b j =
      ((P.vert a).add (P.vert b)).add (turn ((P.vert a).sub (P.vert b)) (phaseValue P.gen j.val)) := by
  have H := j.isLt
  unfold Polygon.dualPhasePoint
  split
  · rename_i h
    have K : j.val=2*(j.val/2) := by omega
    have E : P.vert ⟨j.val/2,by omega⟩=phaseValue P.gen j.val := by
      rw [show phaseValue P.gen j.val=phaseValue P.gen (2*(j.val/2)) from congrArg (phaseValue P.gen) K]
      exact (phase_even_1155 P _).symm
    rw [E]
  · rename_i h
    have x : phaseHighIx j.val=(doublePhaseShift (n:=1155) j).val := by
      unfold phaseHighIx doublePhaseShift
      dsimp only
      omega
    simp only [phaseValue,h,ite_false,x]
    apply point_ext_rc <;> simp only [Polygon.vert,Point.add,Point.sub,turn,Point.cmul] <;> grind only

def puncturedGood1155 (o₁ o₂ j : Nat) : Bool :=
    (j%1155 != o₁%1155) && (j%1155 != o₂%1155)

def reflectedPhase1155 (base : Nat) (flip : Bool) (j : Nat) :=
  (base+(if flip then 2310-j else j))%2310

theorem punctured_good_base1155 (a b : Nat) : ∃ k,k≤2∧puncturedGood1155 a b k=true := by
  have valid (j : Nat) (h : j≤2) (h1 : j≠a%1155) (h2 : j≠b%1155) :
      puncturedGood1155 a b j=true := by
    unfold puncturedGood1155
    rw [Nat.mod_eq_of_lt (by omega : j<1155)]
    simp [h1,h2]
  by_cases a0 : a%1155=0 <;> by_cases b0 : b%1155=0
  · exact ⟨1,by decide,valid 1 (by decide) (by omega) (by omega)⟩
  · by_cases b1 : b%1155=1
    · exact ⟨2,by decide,valid 2 (by decide) (by omega) (by omega)⟩
    · exact ⟨1,by decide,valid 1 (by decide) (by omega) (by omega)⟩
  · by_cases a1 : a%1155=1
    · exact ⟨2,by decide,valid 2 (by decide) (by omega) (by omega)⟩
    · exact ⟨1,by decide,valid 1 (by decide) (by omega) (by omega)⟩
  · exact ⟨0,by decide,valid 0 (by decide) (by omega) (by omega)⟩

theorem punctured_phase_max_gap1155 (o₁ o₂ base : Nat) (f : Bool) (i j : Nat)
    (ij : i<j) (jb : j≤1155) (gap : 3<j-i) :
    ∃ k,i<k ∧ k<j ∧ puncturedGood1155 o₁ o₂ (reflectedPhase1155 base f k)=true := by
  let gen := fun k=>reflectedPhase1155 base f k % 1155
  have D (a b : Nat) (h : a<b) (hb : b≤1155) (short : b-a<1155) : gen a≠gen b := by
    unfold gen reflectedPhase1155
    cases f <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> omega
  have a := D (i+1) (i+2) (by omega) (by omega) (by omega)
  have b := D (i+1) (i+3) (by omega) (by omega) (by omega)
  have c := D (i+2) (i+3) (by omega) (by omega) (by omega)
  have C (k : Nat) (x : gen k≠o₁%1155) (y : gen k≠o₂%1155) :
      puncturedGood1155 o₁ o₂ (reflectedPhase1155 base f k)=true := by
    unfold puncturedGood1155
    change (gen k != o₁%1155) && (gen k != o₂%1155)=true
    simp [x,y]
  by_cases a0 : gen (i+1)=o₁%1155 <;> by_cases b0 : gen (i+1)=o₂%1155
  · exact ⟨i+2,by omega,by omega,C _ (by omega) (by omega)⟩
  · by_cases e : gen (i+2)=o₂%1155
    · exact ⟨i+3,by omega,by omega,C _ (by omega) (by omega)⟩
    · exact ⟨i+2,by omega,by omega,C _ (by omega) e⟩
  · by_cases e : gen (i+2)=o₁%1155
    · exact ⟨i+3,by omega,by omega,C _ (by omega) (by omega)⟩
    · exact ⟨i+2,by omega,by omega,C _ e (by omega)⟩
  · exact ⟨i+1,by omega,by omega,C _ a0 b0⟩

#print axioms actual_dual_grid_phase1155
#print axioms punctured_phase_max_gap1155
end Recovery1155
