import AWGNFourteenthOneGuardTwoRetainedInitialLastTwo
import AWGNFourteenthOneGuardCoverGuardComplete
import AWGNFourteenthOneGuardTwoRetainedInitialUntilShort
import AWGNFourteenthOneGuardFirstTwoRetainedState
import AWGNFourteenthThreePairsTwoGuardsInitialOpposedClosed

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnBisection (StrictSteps)
open AwgnFieldProjection (dot dot_comm coordinates CoordinateIndependent joinVectors)
open AwgnFieldToolkit (le_of_lt)

set_option maxHeartbeats 16000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.one_guard_two_retained_from_first_pair_complete {m n f h : Nat} {base : List (CentroidBlock m)}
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
    Nonempty (DependentSizedSubtargetWitness 4 (fun D=>D∈base) Z B.F (f+1)) ∨
    Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z B.F (f+1)) ∨
    Nonempty (TwoMacroSubtargetWitness base Z B.F (f+1)) ∨ OneMacroTerminalSevenResidual base Z B.F (f+1) := by
  intro V g Id I c Ii Iz cp cz ci out inc
  rcases B.one_guard_two_retained_from_first_pair_until_last_two i j k ij ik jk d l dl hp P K0 sp y yl
    I c Ii Iz cp cz ci out inc with done|⟨L,kd,iz,r,rp,initial,qi,qw,qy,qj,qk,qg,σ,ss,X,route⟩
  · exact done
  have rg : (B.k i+1+(B.k j+1))+B.k k=5 := by rw [hp i,hp j,hp k]
  have rg' : (B.k i+1+(B.k k+1))+B.k j=5 := by rw [hp i,hp k,hp j]
  have slice (v' : Fin (n+7)→R) (qo : ∀ a,dot (joinVectors (B.activatesOneProbes i d)
      (joinVectors (fun a : Fin (B.k j)=>v (B.A j a.succ)) (fun a : Fin (B.k k)=>v (B.A k a.succ))) a) v'=0) :
      ∀ a,dot (B.activatesOneProbes i d a) v'=0 := fun a=>by
    simpa only [joinVectors,Fin.addCases_left] using qo (Fin.castAdd (B.k j+B.k k) a)
  have gswap : ∀ a,dot (joinVectors (B.activatesOneProbes i d)
      (joinVectors (fun a : Fin (B.k k)=>v (B.A k a.succ)) (fun a : Fin (B.k j)=>v (B.A j a.succ))) a) (v (B.D l))=0 := by
    intro a
    refine Fin.addCases (motive:=fun a=>dot (joinVectors (B.activatesOneProbes i d)
      (joinVectors (fun a : Fin (B.k k)=>v (B.A k a.succ)) (fun a : Fin (B.k j)=>v (B.A j a.succ))) a) (v (B.D l))=0)
      (fun a=>by simpa only [joinVectors,Fin.addCases_left] using slice _ qg a) ?_ a
    intro a
    simpa only [joinVectors,Fin.addCases_right] using (Fin.addCases (motive:=fun a=>dot (joinVectors (fun a : Fin (B.k k)=>v (B.A k a.succ))
      (fun a : Fin (B.k j)=>v (B.A j a.succ)) a) (v (B.D l))=0)
      (fun a=>by simpa only [joinVectors,Fin.addCases_left] using B.ed k a.succ l)
      (fun a=>by simpa only [joinVectors,Fin.addCases_right] using B.ed j a.succ l) a)
  rcases route with p|p
  · obtain ⟨jz,_,u,up,bal,_,_⟩ := p
    have eq : (P.cov j).pk.val=(fun a=> -(u*v (B.D l) a)) :=
      funext (fun a=>awgn_add_eq_zero_negative _ _ (bal a))
    exact Or.inr (B.one_guard_cover_guard_complete i j k ij ik jk d l dl P K0 sp y yl j L L.jdis
      σ ss X iz r rp initial jz u up eq rg kd qg (slice _ qk))
  · obtain ⟨kz,_,u,up,bal,_,_⟩ := p
    have eq : (P.cov k).pk.val=(fun a=> -(u*v (B.D l) a)) :=
      funext (fun a=>awgn_add_eq_zero_negative _ _ (bal a))
    exact Or.inr (B.one_guard_cover_guard_complete i k j ik ij (Ne.symm jk) d l dl P K0 sp y yl j L kd
      σ ss X iz r rp initial kz u up eq rg' L.jdis gswap (slice _ qj))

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
