import AWGNFourteenthRankFourLoneGuardInitialUntilMixedPair
import AWGNFourteenthRankFourLoneGuardAfterMixedPairPlane
import AWGNFourteenthSuccessiveGuardsHistoryOpposed
import AWGNFourteenthSuccessiveGuardsTwoRetainedTerminal

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates joinVectors CoordinateIndependent)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 18000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.rank_four_lone_guard_after_mixed_pair_until_triangle {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    (i j k : Fin B.q) (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (d : Fin B.b) (rank : (B.k i+B.k j)+B.k k=4)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+7)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (r : R) (rp : 0<r) (iz : (P.cov i).pk.weight=0)
    (opp : ∀ a,(P.cov i).pk.val a+r*v (B.D d) a=0) :
    let E := B.activatesOneProbes i d
    let T := fun a : Fin (B.k j)=>v (B.A j a.succ)
    let U := fun a : Fin (B.k k)=>v (B.A k a.succ)
    let Q := joinVectors E (joinVectors T U)
    (Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z B.F (f+1)) ∨
      Nonempty (TwoMacroSubtargetWitness base Z B.F (f+1)) ∨ OneMacroTerminalSevenResidual base Z B.F (f+1)) ∨
    ∃ (L : LowOneGuardInitialActivationSevenResidual B i j d P y) (σ : Nat→Nat) (_ss : StrictSteps σ)
      (X : HistoricalCompactOn L.stage P.W0 ω v σ),
      (∀ a b,B.A k a≠B.activatesOneSites i d b) ∧ CoordinateIndependent Q ∧
      (∀ a b,dot (P.W0 a) (Q b)=0) ∧ (∀ a b,dot (Q a) (y b)=0) ∧
      (∀ a,dot (Q a) (P.cov j).pk.val=0) ∧ (∀ a,dot (Q a) (P.cov k).pk.val=0) ∧
      let C : Fin 3→Fin (n+7)→R := Fin.cases X.val (Fin.cases (P.cov j).pk.val (fun _ : Fin 1=>(P.cov k).pk.val))
      let g : Fin 3→R := Fin.cases X.weight (Fin.cases (P.cov j).pk.weight (fun _ : Fin 1=>(P.cov k).pk.weight))
      (∀ a,g a=0) ∧
      (∃ c : Fin 3→R,(∀ i,0<c i) ∧ coordinates C c=(fun _=>0) ∧ CoordinateIndependent (fun i : Fin 2=>C i.succ)) ∧
      (∀ a b,dot (C a) (y b)=0) := by
  intro E T U Q
  rcases B.rank_four_lone_guard_after_mixed_pair_plane i j k ij ik jk d rank P K0 sp y yl r rp iz opp with
    done|⟨L,σ,ss,X,kd,qi,qw,qy,qj,qk,plane⟩
  · exact Or.inl (Or.inl done)
  rcases plane with pair|tri
  · rcases three_plane_opposed_exterior_orient pair with p|p|p
    · obtain ⟨xz,jz,u,up,bal,eo,fy⟩ := p
      exact Or.inl (Or.inr (B.successive_guards_history_opposed j k jk P K0 sp y yl (by omega)
        L.stage L.mem L.inj L.jdis kd L.fdis L.pInd L.pW L.pY L.pTail
        (fun a b=>Fin.addCases (motive:=fun a=>dot (E a) (v (B.A k b))=0)
          (fun a=>by simpa only [E,FourteenthLowFamilyLabelsSevenResidual.activatesOneProbes,joinVectors,Fin.addCases_left] using B.ao i k ik a.succ b)
          (fun _=>by simpa only [E,FourteenthLowFamilyLabelsSevenResidual.activatesOneProbes,joinVectors,Fin.addCases_right] using
            (dot_comm _ _).trans (B.ed k b d)) a)
        σ ss X xz jz u up bal (eo 2 (by decide) (by decide)).2 (fun a=>(fy a).2)
        (fun a=>by simpa only [Q,joinVectors,Fin.addCases_left] using qj (Fin.castAdd (B.k j+B.k k) a))
        (fun a=>by simpa only [Q,joinVectors,Fin.addCases_left] using qk (Fin.castAdd (B.k j+B.k k) a))))
    · obtain ⟨xz,kz,u,up,bal,eo,fy⟩ := p
      exact Or.inl (Or.inr (B.successive_guards_history_opposed k j (Ne.symm jk) P K0 sp y yl (by omega)
        L.stage L.mem L.inj kd L.jdis L.fdis L.pInd L.pW L.pY
        (fun a b=>Fin.addCases (motive:=fun a=>dot (E a) (v (B.A k b))=0)
          (fun a=>by simpa only [E,FourteenthLowFamilyLabelsSevenResidual.activatesOneProbes,joinVectors,Fin.addCases_left] using B.ao i k ik a.succ b)
          (fun _=>by simpa only [E,FourteenthLowFamilyLabelsSevenResidual.activatesOneProbes,joinVectors,Fin.addCases_right] using
            (dot_comm _ _).trans (B.ed k b d)) a) L.pTail
        σ ss X xz kz u up bal (eo 1 (by decide) (by decide)).2 (fun a=>(fy a).2)
        (fun a=>by simpa only [Q,joinVectors,Fin.addCases_left] using qk (Fin.castAdd (B.k j+B.k k) a))
        (fun a=>by simpa only [Q,joinVectors,Fin.addCases_left] using qj (Fin.castAdd (B.k j+B.k k) a))))
    · obtain ⟨jz,kz,u,up,bal,_,_⟩ := p
      refine Or.inl (Or.inr (B.successive_guards_two_retained_terminal j k jk P K0 sp y yl (by omega)
        L.stage L.mem L.inj L.jdis kd L.fdis L.pInd L.pW L.pY L.pTail
        (fun a b=>Fin.addCases (motive:=fun a=>dot (E a) (v (B.A k b))=0)
          (fun a=>by simpa only [E,FourteenthLowFamilyLabelsSevenResidual.activatesOneProbes,joinVectors,Fin.addCases_left] using B.ao i k ik a.succ b)
          (fun _=>by simpa only [E,FourteenthLowFamilyLabelsSevenResidual.activatesOneProbes,joinVectors,Fin.addCases_right] using
            (dot_comm _ _).trans (B.ed k b d)) a)
        σ ss X ?_ jz kz u up bal (fun a=>by simpa only [Q,joinVectors,Fin.addCases_left] using qk (Fin.castAdd (B.k j+B.k k) a))))
      intro b e A' E' stage δ ds Y sep
      let τ := fun t=>stage.σ (δ t)
      have ts : StrictSteps τ := strict_steps_compose_sequences stage.σ δ stage.ss ds
      have ic a b : B.A i a≠A' b := fun e=>sep (Fin.castAdd 1 a) b (by
        simpa only [FourteenthLowFamilyLabelsSevenResidual.activatesOneSites,Fin.addCases_left] using e)
      have dc b : B.D d≠A' b := fun e=>sep (Fin.natAdd (B.k i+1) (0:Fin 1)) b (by
        simpa only [FourteenthLowFamilyLabelsSevenResidual.activatesOneSites,Fin.addCases_right] using e)
      have eq : (P.cov i).pk.val=(fun a=> -(r*v (B.D d) a)) := funext (fun a=>awgn_add_eq_zero_negative _ _ (opp a))
      let sponsor := HistoricalGuardSponsor.ofCover (P.cov i).pk (B.am i) sp (v (B.D d)) r rp iz eq
      have dg := Y.noReturnFromSponsor sp (v (B.D d)) (sponsor.along τ ts) ic (Y.polar _ (B.dm d) dc (B.dz d))
      have ig := Y.orthogonalPositiveCore (B.A i) (B.am i) (B.az i) ic (B.l i) (B.lp i) (B.lz i)
      intro a
      exact Fin.addCases (motive:=fun a=>dot (E a) Y.val=0)
        (fun a=>by simpa only [E,FourteenthLowFamilyLabelsSevenResidual.activatesOneProbes,joinVectors,Fin.addCases_left] using ig a.succ)
        (fun _=>by simpa only [E,FourteenthLowFamilyLabelsSevenResidual.activatesOneProbes,joinVectors,Fin.addCases_right] using dg) a
  · exact Or.inr ⟨L,σ,ss,X,kd,qi,qw,qy,qj,qk,tri⟩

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
