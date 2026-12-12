import AWGNMinimalNonacutePositiveCircuit
import AWGNFourteenthLowDependentPositiveSupportSevenResidual

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent joinVectors)
open AwgnFieldToolkit (le_of_lt)

set_option maxHeartbeats 18000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.guarded_minimal_circuit_seven {m n f h : Nat} {base : List (CentroidBlock m)}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (dep : B.dependent P) :
    ∃ (z : Nat) (E : Fin z→Fin B.q),Function.Injective E ∧ (∀ i,(P.cov (E i)).pk.weight=0) ∧
      let D := joinVectors (fun i=>v (B.D i)) (fun i=>(P.cov (E i)).pk.val)
      ∃ (a : Nat) (I : Fin (a+1)→Fin (B.b+z)) (c : Fin (a+1)→R),
        1≤a ∧ a+1≤B.b+B.q ∧ Function.Injective I ∧
        (∀ i,0<c i) ∧ coordinates (fun i=>D (I i)) c=(fun _=>0) ∧
        (∀ i,CoordinateIndependent (fun j=>D (I (omitFamilyIndex i j)))) ∧
        (∀ j,(∀ i,I i≠j)→∀ i,dot (D (I i)) (D j)=0) := by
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
  have vn (a : Fin B.b) : ∃ j,V a j≠0 := by
    apply Classical.byContradiction
    intro no
    let c : Fin B.b→R := fun j=>if j=a then 1 else 0
    have Z l : coordinates V c l=0 := by
      change finSum (fun j=>c j*V j l)=0
      have eq : (fun j=>c j*V j l)=(fun _=>0) := by
        funext j
        by_cases e : j=a
        · subst j
          have ze : V a l=0 := by
            apply Classical.byContradiction
            exact fun e=>no ⟨l,e⟩
          rw [ze,AwgnFieldToolkit.mul_zero]
        · simp only [c,e,ite_false,AwgnFieldToolkit.zero_mul]
      rw [eq,AwgnFieldProjection.finSum_zero]
    have C := B.dd c Z a
    simp only [c,ite_true] at C
    grind only
  have dn i : ∃ j,D i j≠0 := Fin.addCases (motive:=fun i=>∃ j,D i j≠0)
    (fun i=>by simpa only [D,joinVectors,Fin.addCases_left] using vn i)
    (fun i=>by simpa only [D,X,joinVectors,Fin.addCases_right] using physical_covering_val_nonzero_of_weight_zero (pk (E i)) (Ez i)) i
  obtain ⟨a,I,c,lo,Ii,cp,cz,bi⟩ := minimal_nonacute_positive_circuit D dn off dep
  have za := fin_injective_length_le E Ei
  have ai := fin_injective_length_le I Ii
  have out j (jn : ∀ i,I i≠j) i : dot (D (I i)) (D j)=0 :=
    positive_dependency_polar_is_orthogonal (fun i=>D (I i)) c cp cz (D j) (fun i=>off (I i) j (jn i)) i
  exact ⟨z,E,Ei,Ez,a,I,c,lo,by omega,Ii,cp,cz,bi,out⟩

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
