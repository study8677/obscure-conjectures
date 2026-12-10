import AWGNFixedNormalCompressionGeneral
import AWGNCommonLineCoordinates
import AWGNTriangleMacroCompactTests
import AWGNPhysicalTwoOppositePairsScores
import AWGNOpposingMacroWeightedCrossRates
import AWGNTriangleReferenceGeometry

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm basisVec CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt mul_pos div_mul_cancel)

set_option maxHeartbeats 2300000 in
/-- A nonzero singleton fixes the sign of the only line perpendicular
to the triangle in the moving owner complement. If the triangle remains
bounded, its scores with the finite rows are nonnegative in the limit;
otherwise the two macros diverge in opposite directions and every
finite row tends to zero. -/
theorem simplex_singleton_common_line_routes {n h k : Nat}
    (W0 : Fin n→Fin (n+(h+1))→R) (Wi : CoordinateIndependent W0)
    (e : Fin h→Fin (n+(h+1))→R) (ei : CoordinateIndependent e)
    (en : ∀ i j,dot (W0 j) (e i)=0)
    (U P B : Nat→Fin (n+(h+1))→R) (X : Nat→Fin k→Fin (n+(h+1))→R)
    (w u : Nat→R) (K L : R) (v y : Fin (n+(h+1))→R) (f : Fin k→Fin (n+(h+1))→R)
    (wp : ∀ t,0<w t) (up : ∀ t,0<u t) (L0 : 0≤L)
    (wL : RealConverges w L) (uL : RealConverges u 0) (mass : L+coordSize v=1)
    (mL : ∀ j,RealConverges (fun t=>w t*P t j) (v j))
    (yL : ∀ j,RealConverges (fun t=>u t*B t j) (y j))
    (fL : ∀ i j,RealConverges (fun t=>X t i j) (f i j))
    (vn : ∀ i,dot (W0 i) v=0) (yn : ∀ i,dot (W0 i) y=0)
    (fn : ∀ i j,dot (W0 j) (f i)=0) (yp : 0<dot y y)
    (ve : ∀ i,dot (e i) v=0) (ye : ∀ i,dot (e i) y=0) (fe : ∀ i j,dot (e j) (f i)=0)
    (UV : RelativeScoreTail (fun t=>dot (U t) (B t)) (fun t=>dot (P t) (B t)) K)
    (UX : ∀ i,RelativeScoreTail (fun t=>dot (U t) (X t i)) (fun t=>dot (P t) (X t i)) K)
    (BX : ∀ t i,dot (B t) (X t i)≤K) :
    (0<L ∧ ∃ H : Fin (k+1)→Fin (k+1)→R,(∀ i j,0≤H i j) ∧
       let M : Nat→Fin (k+1)→Fin (n+(h+1))→R := fun t=>Fin.cases (U t) (X t)
       ∀ i j,i≠j→RealConverges (fun t=>dot (M t i) (M t j)) (H i j)) ∨
    (L=0 ∧ (∀ i,f i=(fun _=>0)) ∧ ∃ c : R,0<c ∧ (∀ j,v j= -(c*y j))) := by
  let all : Fin (k+2)→Fin ((n+h)+1)→R := Fin.cases v (Fin.cases y f)
  have an i : ∀ j,dot (W0 j) (all i)=0 := Fin.cases vn (fun i=>Fin.cases yn fn i) i
  have ae i : ∀ j,dot (e j) (all i)=0 := Fin.cases ve (fun i=>Fin.cases ye fe i) i
  let E : Fin (n+h)→Fin ((n+h)+1)→R := AwgnFieldProjection.joinVectors W0 e
  have Ei : CoordinateIndependent E := AwgnFieldProjection.independent_orthogonal_join W0 e Wi ei (fun i j=>en j i)
  obtain ⟨D,pres,_⟩ := fixed_normal_subspace_dot_compression E Ei
  have norm i j : dot (E j) (all i)=0 := by
    refine Fin.addCases (fun j=>?_) (fun j=>?_) j
    · simpa only [E,AwgnFieldProjection.joinVectors,Fin.addCases_left] using an i j
    · simpa only [E,AwgnFieldProjection.joinVectors,Fin.addCases_right] using ae i j
  have gram i j : dot (all i) (all j)=D (all i) 0*D (all j) 0 := by
    rw [←pres _ _ (norm i)]
    unfold dot
    rw [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero]
  obtain ⟨x,c,xp,eq⟩ := rank_one_gram_common_vectors all (fun i=>D (all i) 0) gram y yp
  let jA : Fin (k+2) := 0
  let jB : Fin (k+2) := (0:Fin (k+1)).succ
  let jF (i : Fin k) : Fin (k+2) := i.succ.succ
  have veq : v=(fun j=>c jA*x j) := funext (eq jA)
  have yeq : y=(fun j=>c jB*x j) := funext (eq jB)
  have as0 (zeroL : L=0) : c jA≠0 := by
    intro H
    have Z : v=(fun _=>0) := by rw [veq,H];funext j;rw [AwgnFieldToolkit.zero_mul]
    rw [zeroL,AwgnFieldToolkit.zero_add,Z] at mass
    have C : coordSize (fun _ : Fin (n+(h+1))=>(0:R))=0 := by
      simp only [coordSize,show realAbs (0:R)=0 by unfold realAbs;split <;> grind only,AwgnFieldProjection.finSum_zero]
    rw [C] at mass
    grind only
  have bs0 : c jB≠0 := by
    intro H
    have Y : y=(fun _=>0) := by rw [yeq,H];funext j;rw [AwgnFieldToolkit.zero_mul]
    rw [Y,AwgnFieldProjection.dot_zero_right] at yp
    grind only
  have xf i j : RealConverges (fun t=>X t i j) (c (jF i)*x j) := by
    have e:=eq (jF i) j
    change f i j=_ at e
    rw [←e];exact fL i j
  have Id i : RelativeScoreTail (fun t=>dot (B t) (X t i)) (fun t=>dot (B t) (X t i)) K :=
    ⟨fun t=>BX t i,fun _=>0,fun _=>0,fun _=>AwgnFieldToolkit.le_refl,fun _=>AwgnFieldToolkit.le_refl,
      limit_const 0,limit_const 0,fun t=>by
        have E : dot (B t) (X t i)-dot (B t) (X t i)=0 := by grind only
        rw [E];unfold realAbs;split <;> grind only⟩
  have routes := two_macro_shared_line_routes U B P B X X K w u L 0 (c jA) (c jB) x (fun i=>c (jF i)) xp
    L0 AwgnFieldToolkit.le_refl (fun t=>le_of_lt (wp t)) (fun t=>le_of_lt (up t))
    wL uL as0 (fun _=>bs0) (fun j=>by simpa only [veq] using mL j) (fun j=>by simpa only [yeq] using yL j) xf xf UV UX Id
  rcases routes with h|h|h|⟨hL,_,prod,F⟩
  · exact False.elim (by have T:=h.1.2;grind only)
  · exact Or.inl ⟨h.1,one_macro_on_common_line_clique U X x (c jA/L) (fun i=>c (jF i))
      h.2.2.1 h.2.2.2.1 h.2.2.2.2 xf⟩
  · exact False.elim (by have T:=h.2.1;grind only)
  · have Y : ∀ i,f i=(fun _=>0) := by
      intro i;funext j
      have E := eq (jF i) j
      change f i j=_ at E
      rwa [F,AwgnFieldToolkit.zero_mul] at E
    let z := -(c jA/c jB)
    have qp : 0<z := by
      have H := mul_pos (show 0< -(c jA*c jB) by grind only)
        (inverse_positive_of_positive _ (show 0<c jB*c jB by
          by_cases P : 0<c jB
          · exact mul_pos P P
          · have H := mul_pos (show 0< -(c jB) by have Q:=bs0;grind only) (show 0< -(c jB) by have Q:=bs0;grind only)
            grind only))
      have J := div_mul_cancel (a:=1) bs0
      dsimp [z]
      grind only
    refine Or.inr ⟨hL,Y,z,qp,fun j=>?_⟩
    rw [veq,yeq]
    have J := div_mul_cancel (a:=c jA) bs0
    dsimp [z]
    grind only

end AwgnCompletion
open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for a in ← Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do
          throwError m!"unexpected axiom {a} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
