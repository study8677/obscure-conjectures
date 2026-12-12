import AWGNFourteenthLowDependentPositiveSupportSevenResidual
import AWGNActiveSupportHasTwo

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum joinVectors)

set_option maxHeartbeats 19000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.three_low_pairs_active_support {m n f h : Nat} {base : List (CentroidBlock m)}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h) (hq : B.q=3) (small : h≤6)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l) (dep : B.dependent P) :
    ∃ (a : Nat) (I : Fin a→Fin B.q) (c : Fin a→R), (a=2 ∨ a=3) ∧ Function.Injective I ∧
      (∀ i,(P.cov (I i)).pk.weight=0) ∧ (∀ i,0<c i) ∧
      coordinates (fun i=>(P.cov (I i)).pk.val) c=(fun _=>0) := by
  have cb := B.min_count
  have hb : B.b=0 := by omega
  obtain ⟨z,E,Ei,Ez,c,c0,⟨p,pp⟩,cz,o,_⟩ := B.active_positive_dependence P dep
  let D := joinVectors (fun i=>v (B.D i)) (fun i=>(P.cov (E i)).pk.val)
  have c' : ∃ j,0<c j := ⟨Fin.natAdd B.b p,pp⟩
  have d0 i : ∃ j,D i j≠0 := by
    refine Fin.addCases (motive:=fun i=>∃ j,D i j≠0) ?_ ?_ i
    · intro i
      have H := i.isLt
      omega
    · intro i
      simpa only [D,joinVectors,Fin.addCases_right] using
        physical_covering_val_nonzero_of_weight_zero (P.cov (E i)).pk (Ez i)
  obtain ⟨a,k,count,low,take,stay,ti,si,tp,sz,dis,sum,cross⟩ :=
    partition_nonzero_dependence_into_at_least_two D d0 c c0 c' cz o
  have zb := fin_injective_length_le E Ei
  have hi : a=2 ∨ a=3 := by omega
  let J := fun i : Fin a=> (⟨(take i).val,by have H:=(take i).isLt;omega⟩ : Fin z)
  have eq i : Fin.natAdd B.b (J i)=take i := by
    apply Fin.ext
    change B.b+(take i).val=(take i).val
    omega
  let I := fun i=>E (J i)
  have Ii : Function.Injective I := fun i j h=>ti (by rw [←eq i,←eq j,Ei h])
  refine ⟨a,I,(fun i=>c (take i)),hi,Ii,(fun i=>Ez (J i)),tp,?_⟩
  have e : (fun i=>D (take i))=(fun i=>(P.cov (I i)).pk.val) := by
    funext i
    rw [←eq i]
    simp only [D,joinVectors,Fin.addCases_right,I]
  rwa [←e]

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
