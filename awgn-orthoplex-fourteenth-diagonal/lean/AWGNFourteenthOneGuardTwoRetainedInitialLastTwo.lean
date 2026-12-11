import AWGNFourteenthOneGuardHistoryGuardOpposed
import AWGNFourteenthOneGuardTwoRetainedInitialUntilShort
import AWGNFourteenthOneGuardFirstTwoRetainedState
import AWGNFourteenthThreePairsTwoGuardsInitialOpposedClosed

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnBisection (StrictSteps)
open AwgnFieldProjection (dot dot_comm coordinates CoordinateIndependent joinVectors)
open AwgnFieldToolkit (le_of_lt)

set_option maxHeartbeats 16000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.one_guard_two_retained_from_first_pair_until_last_two {m n f h : Nat} {base : List (CentroidBlock m)}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    (i j k : Fin B.q) (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (d l : Fin B.b) (dl : d≠l) (hp : ∀ i,B.k i=1)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+7)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j)) :
    let V : Fin (B.q+(B.b+f))→Fin (n+7)→R :=
      Fin.addCases (fun a=>(P.cov a).pk.val) (Fin.addCases (fun a=>v (B.D a)) y)
    let g : Fin (B.q+(B.b+f))→R :=
      Fin.addCases (fun a=>(P.cov a).pk.weight) (Fin.addCases (fun _ : Fin B.b=>(0:R)) (fun _ : Fin f=>1))
    let Id : Fin 2→Fin (B.q+(B.b+f)) := Fin.cases (Fin.castAdd (B.b+f) i) (fun _=>Fin.natAdd B.q (Fin.castAdd f d))
    ∀ (I : Fin 2→Fin (B.q+(B.b+f))) (c : Fin 2→R),Function.Injective I → (∀ a,g (I a)=0) →
      (∀ a,0<c a) → coordinates (fun a=>V (I a)) c=(fun _=>0) →
      (∀ a,CoordinateIndependent (fun b=>V (I (omitFamilyIndex a b)))) →
      (∀ a,(∀ b,I b≠a)→∀ b,dot (V (I b)) (V a)=0) →
      (∀ a,∃ b,Id b=I a) →
    (Nonempty (DependentSizedSubtargetWitness 4 (fun D=>D∈base) Z B.F (f+1)) ∨
      Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z B.F (f+1)) ∨
      Nonempty (TwoMacroSubtargetWitness base Z B.F (f+1)) ∨ OneMacroTerminalSevenResidual base Z B.F (f+1)) ∨
    ∃ L : LowOneGuardInitialActivationSevenResidual B i j d P y,
      (∀ u l,B.A k u≠B.activatesOneSites i d l) ∧
      (P.cov i).pk.weight=0 ∧ ∃ (r : R),0<r ∧ (P.cov i).pk.val=(fun a=> -(r*v (B.D d) a)) ∧
      let T := fun a : Fin (B.k j)=>v (B.A j a.succ)
      let U := fun a : Fin (B.k k)=>v (B.A k a.succ)
      let E := B.activatesOneProbes i d
      let Q := joinVectors E (joinVectors T U)
      CoordinateIndependent Q ∧
      (∀ a b,dot (P.W0 a) (Q b)=0) ∧ (∀ u a,dot (Q u) (y a)=0) ∧
      (∀ u,dot (Q u) (P.cov j).pk.val=0) ∧ (∀ u,dot (Q u) (P.cov k).pk.val=0) ∧
      (∀ u,dot (Q u) (v (B.D l))=0) ∧
      ∃ σ : Nat→Nat,∃ _ss : StrictSteps σ,∃ X : HistoricalCompactOn L.stage P.W0 ω v σ,
        let C : Fin 4→Fin (n+7)→R := Fin.addCases (m:=3) (n:=1)
          (Fin.cases X.val (Fin.cases (P.cov j).pk.val (fun _ : Fin 1=>(P.cov k).pk.val))) (fun _=>v (B.D l))
        let g : Fin 4→R := Fin.addCases (m:=3) (n:=1)
          (Fin.cases X.weight (Fin.cases (P.cov j).pk.weight (fun _ : Fin 1=>(P.cov k).pk.weight))) (fun _=>0)
        FourLabelOpposedExterior C g y 1 3 ∨ FourLabelOpposedExterior C g y 2 3 := by
  intro V g Id I c Ii Iz cp cz ci out inc
  rcases B.one_guard_two_retained_from_first_pair_until_last_three i j k ij ik jk d l dl hp P K0 sp y yl
    I c Ii Iz cp cz ci out inc with done|⟨L,kd,iz,r,rp,initial,qi,qw,qy,qj,qk,qg,σ,ss,X,route⟩
  · exact Or.inl done
  rcases route with p|other
  · obtain ⟨xz,_,u,up,bal,eo,fy⟩ := p
    have gj := (eo 1 (by decide) (by decide)).2
    have gk := (eo 2 (by decide) (by decide)).2
    change dot (v (B.D l)) (P.cov j).pk.val=0 at gj
    change dot (v (B.D l)) (P.cov k).pk.val=0 at gk
    have eq : X.val=(fun a=> -(u*v (B.D l) a)) := funext (fun a=>awgn_add_eq_zero_negative _ _ (bal a))
    exact Or.inl (Or.inr (B.one_guard_history_guard_opposed i j k ij ik jk d l dl P K0 sp y yl (hp i) (hp j) (hp k)
      L kd σ ss X iz r rp initial xz u up eq gj gk (fun a=>(fy a).2) qi qw qy qj qk qg))
  · exact Or.inr ⟨L,kd,iz,r,rp,initial,qi,qw,qy,qj,qk,qg,σ,ss,X,other⟩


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
