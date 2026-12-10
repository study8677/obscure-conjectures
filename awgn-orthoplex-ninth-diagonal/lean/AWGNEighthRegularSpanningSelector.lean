import AWGNEighthSpanningRegularCompact
import AWGNEighthPairTwoPolarCompactDispatch

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm dot_coordinates coordinates finSum joinVectors CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt mul_nonneg)

set_option maxHeartbeats 4200000 in
theorem ambient_full_polar_negative_cone {h d : Nat}
    (Head : Fin h→Fin (h+d)→R) (HI : CoordinateIndependent Head)
    (V : Fin d→Fin (h+d)→R) (VI : CoordinateIndependent V)
    (Vn : ∀ i j,dot (Head i) (V j)=0)
    (off : ∀ i j,i≠j→dot (V i) (V j)≤0)
    (x : Fin (h+d)→R) (nx : ∀ i,dot (Head i) x=0)
    (pol : ∀ i,dot (V i) x≤0) :
    ∃ c : Fin d→R,(∀ i,0≤c i) ∧ x=(fun j=> -(coordinates V c j)) ∧
      ∀ i j,c i=0→0<c j→dot (V i) (V j)=0 := by
  let J := joinVectors Head V
  have JI : CoordinateIndependent J := AwgnFieldProjection.independent_orthogonal_join Head V HI VI Vn
  have span : ∃ a : Fin d→R,coordinates V a=x := by
    let a := projectionCoefficients V VI x
    let y := orthogonalResidual V VI x
    have Hy i : dot (Head i) y=0 := by
      change dot (Head i) (fun j=>x j-coordinates V a j)=0
      rw [AwgnFieldProjection.dot_sub,nx,dot_coordinates]
      have eq : (fun j=>a j*dot (Head i) (V j))=(fun _=>0) := by
        funext j;rw [Vn,AwgnFieldToolkit.mul_zero]
      rw [eq,AwgnFieldProjection.finSum_zero]
      grind only
    have Vy i : dot (V i) y=0 := orthogonal_residual_spec _ _ _ _
    have Jy i : dot y (J i)=0 := by
      rw [dot_comm]
      exact Fin.addCases (motive:=fun i=>dot (J i) y=0)
        (fun i=>by simpa only [J,joinVectors,Fin.addCases_left] using Hy i)
        (fun i=>by simpa only [J,joinVectors,Fin.addCases_right] using Vy i) i
    obtain ⟨u,uY⟩ := AwgnFieldProjection.basis_spans J JI y
    have yy : dot y y=0 := by
      have T := congrArg (dot y) uY
      rw [dot_coordinates] at T
      have eq : (fun i=>u i*dot y (J i))=(fun _=>0) := by funext i;rw [Jy,AwgnFieldToolkit.mul_zero]
      rw [eq,AwgnFieldProjection.finSum_zero] at T
      exact T.symm
    refine ⟨a,?_⟩
    funext j
    have Y := AwgnFieldProjection.dot_self_eq_zero y yy j
    change x j-coordinates V a j=0 at Y
    grind only
  obtain ⟨a,ha⟩ := span
  have polar i : dot (V i) (coordinates V a)≤0 := by rw [ha];exact pol i
  have N := nonacute_polar_coordinates_nonpositive V a VI off polar
  let c := fun i=> -(a i)
  have c0 i : 0≤c i := by dsimp [c];have V:=N i;grind only
  have cp : coordinates V c=(fun j=> -(x j)) := by
    funext j
    have E : (fun i=>c i*V i j)=(fun i=>(0:R)-a i*V i j) := by funext i;dsimp [c];grind only
    unfold coordinates
    rw [E,AwgnFieldProjection.finSum_sub,AwgnFieldProjection.finSum_zero]
    have Z := congrFun ha j
    change finSum (fun i=>a i*V i j)=x j at Z
    grind only
  refine ⟨c,c0,?_,?_⟩
  · funext j;have E:=congrFun cp j;grind only
  · intro i j hz hp
    apply nonacute_polar_unused_orthogonal V c c0 off ?_ i j hz hp
    intro l
    rw [cp,show (fun j=> -(x j))=(fun j=>(-1:R)*x j) by funext j;grind only,dot_scale_right_real]
    have H := pol l
    grind only

set_option maxHeartbeats 3000000 in
theorem single_macro_spanning_regular_dispatch {h d k : Nat}
    (Head : Fin h→Fin (h+d)→R) (HI : CoordinateIndependent Head)
    (V : Fin d→Fin (h+d)→R) (VI : CoordinateIndependent V)
    (Vn : ∀ i j,dot (Head i) (V j)=0)
    (off : ∀ i j,i≠j→dot (V i) (V j)≤0)
    (U P : Nat→Fin (h+d)→R) (F : Nat→Fin k→Fin (h+d)→R)
    (ω K : R) (w : Nat→R) (x : Fin (h+d)→R) (z : Fin k→Fin (h+d)→R)
    (ω0 : 0≤ω) (w0 : ∀ t,0≤w t) (wL : RealConverges w ω)
    (xL : ∀ j,RealConverges (fun t=>w t*P t j) (x j))
    (zL : ∀ i j,RealConverges (fun t=>F t i j) (z i j))
    (xn : ∀ j,dot (Head j) x=0) (zn : ∀ i j,dot (Head j) (z i)=0)
    (mass : ω+coordSize x=1)
    (px : ∀ i,dot (V i) x≤0) (pz : ∀ i j,dot (V i) (z j)≤0)
    (UF : ∀ i,RelativeScoreTail (fun t=>dot (U t) (F t i)) (fun t=>dot (P t) (F t i)) K) :
    HasTargetDotEdges (k+1) (fun t=>Fin.cases (U t) (F t)) ∨
    (ω=0 ∧ 0<dot x x ∧
      ∃ c : Fin d→R,(∀ i,0≤c i) ∧ x=(fun j=> -(coordinates V c j)) ∧
        (∀ i j,c i=0→0<c j→dot (V i) (V j)=0) ∧
        (∀ i,0<c i→∀ j,dot (V i) (z j)=0)) := by
  by_cases ωp : 0<ω
  · left
    let y := fun j=>x j/ω
    have yL j := recovery_limit_when_weight_positive _ _ _ _ ωp wL (xL j)
    have yEq : y=(fun j=>(1/ω)*x j) := by funext j;dsimp [y];grind only
    have yn j : dot (Head j) y=0 := by rw [yEq,dot_scale_right_real,xn,AwgnFieldToolkit.mul_zero]
    let B : Fin (k+1)→Fin (h+d)→R := Fin.cases y z
    apply bounded_macro_spanning_regular_clique Head HI V VI Vn off _ B
    · exact fun i j=>Fin.cases (yn i) (fun l=>zn l i) j
    · intro i j
      refine Fin.cases ?_ (pz i) j
      change dot (V i) y≤0
      rw [yEq,dot_scale_right_real]
      have H := px i
      have N := mul_nonneg (le_of_lt (inverse_positive_of_positive _ ωp))
        (show 0≤ -(dot (V i) x) by grind only)
      grind only
    · exact bounded_insert_score_limits U P F y z K yL zL UF
  · have ωz : ω=0 := by grind only
    have xP : 0<dot x x := centroid_heavy_self_positive _
      (by simpa only [ωz,AwgnFieldToolkit.zero_add] using mass)
    obtain ⟨c,c0,xe,sep⟩ := ambient_full_polar_negative_cone Head HI V VI Vn off x xn px
    have wZ : RealConverges w 0 := by simpa only [ωz] using wL
    have xz i : dot x (z i)≤0 :=
      compact_relative_polar_with_finite _ P (fun t=>F t i) w K x (z i) (UF i) w0 wZ xL (zL i)
    refine Or.inr ⟨ωz,xP,c,c0,xe,sep,?_⟩
    intro i hi j
    let v := fun l=> -(c l*dot (V l) (z j))
    have v0 l : 0≤v l := by
      have H := mul_nonneg (c0 l) (show 0≤ -(dot (V l) (z j)) by have P:=pz l j;grind only)
      dsimp [v];grind only
    have vs : finSum v=dot x (z j) := by
      rw [xe,show (fun j=> -(coordinates V c j))=(fun j=>(-1:R)*coordinates V c j) by
        funext j;grind only,dot_scale_left_real,dot_comm (coordinates V c),dot_coordinates]
      have E : v=(fun l=>(-1:R)*(c l*dot (z j) (V l))) := by
        funext l;dsimp [v];rw [dot_comm (z j)];grind only
      rw [E,AwgnFieldProjection.finSum_scale]
    have H := nonnegative_finSum_term_le v v0 i
    rw [vs] at H
    have W := xz j
    have B := pz i j
    by_cases E : dot (V i) (z j)=0
    · exact E
    · have F := AwgnFieldToolkit.mul_pos hi (show 0< -(dot (V i) (z j)) by grind only)
      dsimp [v] at H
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
