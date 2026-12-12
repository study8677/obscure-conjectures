import AWGNFourteenthOneGuardSecondaryFullTetraCircuit
import AWGNHistoryTwoRetainedGuardThreeSpace
import AWGNFourteenthOneGuardTwoRetainedFirstDispatch

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates joinVectors CoordinateIndependent)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 12500000 in
theorem FourteenthLowFamilyLabelsSevenResidual.one_guard_two_retained_secondary_at_most_three {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h) (i j k : Fin B.q) (jk : j≠k) (d l : Fin B.b) (dl : d≠l)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (sp : ∀ t,0<s t) (y : Fin f→Fin (n+7)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (rank : B.k i+1=2) (hj : B.k j=1) (hk : B.k k=1) (K0 : 0≤K)
    (L : LowOneGuardInitialActivationSevenResidual B i j d P y)
    (kd : ∀ u l,B.A k u≠B.activatesOneSites i d l) :
    let T := fun a : Fin (B.k j)=>v (B.A j a.succ)
    let U := fun a : Fin (B.k k)=>v (B.A k a.succ)
    let E := B.activatesOneProbes i d
    let Q := joinVectors E (joinVectors T U)
    CoordinateIndependent Q →
    (∀ a b,dot (P.W0 a) (Q b)=0) → (∀ u a,dot (Q u) (y a)=0) →
    (∀ u,dot (Q u) (P.cov j).pk.val=0) → (∀ u,dot (Q u) (P.cov k).pk.val=0) →
    (∀ u,dot (Q u) (v (B.D l))=0) →
    (Nonempty (DependentSizedSubtargetWitness 4 (fun D=>D∈base) Z B.F (f+1)) ∨
    OneMacroTerminalSevenResidual base Z B.F (f+1)) ∨
    ∃ σ : Nat→Nat,∃ _ss : StrictSteps σ,∃ X : HistoricalCompactOn L.stage P.W0 ω v σ,
      let V : Fin (3+(1+f))→Fin (n+7)→R := Fin.addCases
        (Fin.cases X.val (Fin.cases (P.cov j).pk.val (fun _ : Fin 1=>(P.cov k).pk.val))) (Fin.addCases (fun _ : Fin 1=>v (B.D l)) y)
      let g : Fin (3+(1+f))→R := Fin.addCases
        (Fin.cases X.weight (Fin.cases (P.cov j).pk.weight (fun _ : Fin 1=>(P.cov k).pk.weight)))
        (Fin.addCases (fun _ : Fin 1=>(0:R)) (fun _ : Fin f=>1))
      ∃ (a : Nat) (I : Fin (a+1)→Fin (3+(1+f))) (c : Fin (a+1)→R),
        1≤a ∧ a≤2 ∧ Function.Injective I ∧ (∀ i,g (I i)=0) ∧ (∀ i,0<c i) ∧
        coordinates (fun i=>V (I i)) c=(fun _=>0) ∧
        (∀ j,CoordinateIndependent (fun i=>V (I (omitFamilyIndex j i)))) ∧
        (∀ j,(∀ i,I i≠j)→∀ i,dot (V (I i)) (V j)=0) := by
  intro T U E Q qi qw qy qj qk qg
  have sz : (B.k i+1)+(B.k j+B.k k)=4 := by omega
  rcases B.one_guard_two_retained_secondary_three_space i j k jk d l dl P sp y yl sz L kd qi qw qy qj qk qg with
    done|⟨σ,ss,X,a,I,c,al,ah,ii,iz,cp,cz,ci,out⟩
  · exact Or.inl (Or.inl done)
  by_cases full : a=3
  · subst a
    exact Or.inl (Or.inr (B.one_guard_secondary_full_tetra_circuit i j k jk d l dl P K0 sp y yl rank hj hk
      L kd σ ss X I c ii iz cp cz ci out qi qw qy qj qk qg))
  · exact Or.inr ⟨σ,ss,X,a,I,c,al,by omega,ii,iz,cp,cz,ci,out⟩

end AwgnCompletion
open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for ax in ← Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains ax do
          throwError m!"unexpected axiom {ax} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
