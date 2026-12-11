import AWGNFourteenthBothGuardsTwoRetainedOpposedOnly
import AWGNFourteenthBothGuardsInitialBalance
import AWGNThreePlaneOpposedPairOrientation

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum joinVectors CoordinateIndependent)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 16000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.one_pair_both_guards_circuit_closed {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    (hb : B.b=2) (i j k : Fin B.q) (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (hp : ∀ a,B.k a=1)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+7)→R)
    (yl : ∀ a b,RealConverges (fun t=>Z t (B.F a) b) (y a b)) :
    let V : Fin (B.q+(B.b+f))→Fin (n+7)→R :=
      Fin.addCases (fun a=>(P.cov a).pk.val) (Fin.addCases (fun a=>v (B.D a)) y)
    let g : Fin (B.q+(B.b+f))→R :=
      Fin.addCases (fun a=>(P.cov a).pk.weight) (Fin.addCases (fun _ : Fin B.b=>(0:R)) (fun _ : Fin f=>1))
    ∀ (I : Fin 3→Fin (B.q+(B.b+f))) (c : Fin 3→R),
      Function.Injective I → (∀ a,g (I a)=0) → (∀ a,0<c a) →
      coordinates (fun a=>V (I a)) c=(fun _=>0) →
      (∀ a,CoordinateIndependent (fun b=>V (I (omitFamilyIndex a b)))) →
      (∀ a,∃ b,B.onePairTwoGuardIndices hb i b=I a) →
    Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z B.F (f+1)) ∨
    Nonempty (TwoMacroSubtargetWitness base Z B.F (f+1)) ∨
    OneMacroTerminalSevenResidual base Z B.F (f+1) := by
  intro V g I c inj wz cp dep bas inc
  rcases B.both_guards_two_retained_opposed_only hb i j k ij ik jk hp P K0 sp y yl I c inj wz cp dep bas inc with
    done|⟨L,σ,ss,X,kd,_,_,_,_,qk,⟨jz,kz,c',cp',opp,_,_⟩⟩
  · exact done
  obtain ⟨iz,r,rp,bal⟩ := B.all_guards_initial_balance hb i P y I c inj wz cp dep bas inc
  have Ek a : dot (B.activatesAllProbes i a) (P.cov k).pk.val=0 := by
    simpa only [joinVectors,Fin.addCases_left] using qk (Fin.castAdd (B.k j+B.k k) a)
  exact Or.inr (B.both_guards_two_retained_terminal i j k ij ik jk P K0 sp y yl
    (by rw [hp i,hp j,hp k,hb]) L kd σ ss X iz r rp bal jz kz c' cp' opp Ek)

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
