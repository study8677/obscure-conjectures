import AWGNFourteenthLowVariableSimplexLabelsSevenResidual
import AWGNNonacutePositiveDependenceSupport

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent joinVectors)
open AwgnFieldToolkit (le_of_lt)

set_option maxHeartbeats 22000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.active_positive_dependence {m n f h : Nat} {base : List (CentroidBlock m)}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (dep : B.dependent P) :
    ∃ (z : Nat) (E : Fin z→Fin B.q), Function.Injective E ∧ (∀ i,(P.cov (E i)).pk.weight=0) ∧
      let D := joinVectors (fun i=>v (B.D i)) (fun i=>(P.cov (E i)).pk.val)
      ∃ c : Fin (B.b+z)→R,(∀ i,0≤c i) ∧ (∃ i,0<c (Fin.natAdd B.b i)) ∧
        coordinates D c=(fun _=>0) ∧
        (∀ i j,c i=0→0<c j→dot (D i) (D j)=0) ∧
        ∀ x:Fin (n+7)→R,(∀ i,dot (D i) x≤0)→∀ i,0<c i→dot (D i) x=0 := by
  classical
  obtain ⟨z,E,Ei,Ez,dep⟩ := dep
  let pk := fun i=>(P.cov i).pk
  let V := fun i=>v (B.D i)
  let U := fun t i=>coordinates (fun j=>Z t (B.A i j)) ((pk i).α t)
  let Q := fun t i=>orthogonalResidual (fun j=>P.W t ((pk i).p j)) ((pk i).h t) (U t i)
  let w := fun t i=>compactSiteWeight (fun _ : Fin 1=>Q t i) 0
  let u := fun t i=>compactSiteWeight (fun _ : Fin 1=>Z t (B.D i)) 0
  let X := fun i=>(pk (E i)).val
  have wL i : RealConverges (fun t=>w t (E i)) 0 := by
    simpa only [Ez i,id,pk] using (pk (E i)).weightL
  have xl i j : RealConverges (fun t=>w t (E i)*Q t (E i) j) (X i j) := (pk (E i)).valL j
  have mix i j : dot (V i) (X j)≤0 := by
    rw [dot_comm]
    exact normalized_relative_pair_score_nonpositive _ (fun t=>Q t (E j)) (fun t=>Z t (B.D i))
      (fun t=>w t (E j)) (fun t=>u t i) K 0 0 (X j) (V i)
      (covering_simplex_external_relative (pk (E j)) _ (B.dm i) (B.da i (E j)))
      (fun t=>le_of_lt (compact_weight_positive _ _)) (fun t=>le_of_lt (compact_weight_positive _ _))
      (wL j) (by simpa only [B.dz] using P.iw _ (B.dm i)) (by rw [AwgnFieldToolkit.zero_mul])
      (xl j) (fun l=>P.iv _ (B.dm i) l)
  have cross i j (ne : i≠j) : dot (X i) (X j)≤0 := by
    exact normalized_relative_pair_score_nonpositive _ (fun t=>Q t (E i)) (fun t=>Q t (E j))
      (fun t=>w t (E i)) (fun t=>w t (E j)) K 0 0 (X i) (X j)
      (covering_simplex_relative_cross (pk (E i)) (pk (E j)) (B.am (E j))
        (B.dis (E j) (E i) (fun e=>ne (Ei e.symm))) P.frame.2.1)
      (fun t=>le_of_lt (compact_weight_positive _ _)) (fun t=>le_of_lt (compact_weight_positive _ _))
      (wL i) (wL j) (by rw [AwgnFieldToolkit.zero_mul]) (xl i) (xl j)
  let D := joinVectors V X
  have off i j (ne : i≠j) : dot (D i) (D j)≤0 := by
    revert ne
    refine Fin.addCases (motive:=fun i=>i≠j→dot (D i) (D j)≤0) ?_ ?_ i
    · intro i
      refine Fin.addCases (motive:=fun j=>Fin.castAdd z i≠j→dot (D (Fin.castAdd z i)) (D j)≤0) ?_ ?_ j
      · intro j n
        simpa only [D,V,joinVectors,Fin.addCases_left] using B.doff i j (fun e=>n (congrArg (Fin.castAdd z) e))
      · intro j _
        simpa only [D,joinVectors,Fin.addCases_left,Fin.addCases_right] using mix i j
    · intro i
      refine Fin.addCases (motive:=fun j=>Fin.natAdd B.b i≠j→dot (D (Fin.natAdd B.b i)) (D j)≤0) ?_ ?_ j
      · intro j _
        simpa only [D,joinVectors,Fin.addCases_left,Fin.addCases_right,dot_comm] using mix j i
      · intro j ne
        simpa only [D,joinVectors,Fin.addCases_right] using cross i j (fun e=>ne (congrArg (Fin.natAdd B.b) e))
  obtain ⟨c,c0,cp,cz,ort,pol⟩ := dependent_nonacute_has_positive_support D off dep
  refine ⟨z,E,Ei,Ez,c,c0,?_,cz,ort,pol⟩
  apply Classical.byContradiction
  intro none
  have no i : c (Fin.natAdd B.b i)=0 := by
    have A := c0 (Fin.natAdd B.b i)
    have F := fun k : 0<c (Fin.natAdd B.b i)=>none ⟨i,k⟩
    grind only
  have Q0 j : coordinates V (fun i=>c (Fin.castAdd z i)) j=0 := by
    have F := congrFun cz j
    rw [show D=joinVectors V X from rfl,AwgnFieldProjection.join_coordinates] at F
    simp only [no,coordinates,AwgnFieldToolkit.zero_mul,AwgnFieldProjection.finSum_zero,AwgnFieldToolkit.add_zero] at F ⊢
    exact F
  have Q1 := B.dd _ Q0
  obtain ⟨i,p⟩ := cp
  exact Fin.addCases (motive:=fun i=>0<c i→False)
    (fun j h=>by have H:=Q1 j;grind only) (fun j h=>by have H:=no j;grind only) i p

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
