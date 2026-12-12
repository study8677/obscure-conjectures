import AWGNFourteenthOpposedTwoGuardAllRoutesClosed
import AWGNFourteenthRankThreeOpposedActualEntry

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum CoordinateIndependent)

set_option maxHeartbeats 11000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.three_pairs_two_guards_initial_opposed_closed {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h) (i j k : Fin B.q) (ij : i≠j) (ki : k≠i) (kj : k≠j)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (rank : (B.k i+B.k j)+B.k k=3) (hb : B.b=2)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+7)→R) (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j)) :
    let V : Fin (B.q+(B.b+f))→Fin (n+7)→R :=
      Fin.addCases (fun a=>(P.cov a).pk.val) (Fin.addCases (fun a=>v (B.D a)) y)
    let g : Fin (B.q+(B.b+f))→R :=
      Fin.addCases (fun a=>(P.cov a).pk.weight) (Fin.addCases (fun _ : Fin B.b=>(0:R)) (fun _ : Fin f=>1))
    let Id : Fin 2→Fin (B.q+(B.b+f)) := Fin.cases (Fin.castAdd (B.b+f) i) (fun _=>Fin.castAdd (B.b+f) j)
    ∀ (I : Fin 2→Fin (B.q+(B.b+f))) (c : Fin 2→R),Function.Injective I → (∀ a,g (I a)=0) →
      (∀ a,0<c a) → coordinates (fun a=>V (I a)) c=(fun _=>0) →
      (∀ a,CoordinateIndependent (fun b=>V (I (omitFamilyIndex a b)))) →
      (∀ a,∃ b,Id b=I a) →
      Nonempty (DependentSizedSubtargetWitness 4 (fun D=>D∈base) Z B.F (f+1)) ∨
      Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z B.F (f+1)) ∨
      Nonempty (TwoMacroSubtargetWitness base Z B.F (f+1)) ∨ OneMacroTerminalSevenResidual base Z B.F (f+1) := by
  intro V g Id I c Ii Iz cp cz ci inc
  obtain ⟨cov,z,zp,zz,_⟩ := contained_full_circuit_reindex V I Id Ii inc c cp cz ci
  have e0 : V (Id 0)=(P.cov i).pk.val := by simp only [Id,V,Fin.cases_zero,Fin.addCases_left]
  have e1 : V (Id 1)=(P.cov j).pk.val := by
    change V (Id ((0:Fin 1).succ))=(P.cov j).pk.val
    simp only [Id,V,Fin.cases_succ,Fin.addCases_left]
  have iz : (P.cov i).pk.weight=0 := by
    obtain ⟨a,he⟩ := cov 0
    simpa only [he,Id,g,Fin.cases_zero,Fin.addCases_left] using Iz a
  have jz : (P.cov j).pk.weight=0 := by
    obtain ⟨a,he⟩ := cov 1
    have z := Iz a
    rw [he] at z
    change g (Id ((0:Fin 1).succ))=0 at z
    simpa only [g,Id,Fin.cases_succ,Fin.addCases_left] using z
  have cancel : PositivePairCancellation (P.cov i).pk.val (P.cov j).pk.val := by
    refine ⟨z 0,z 1,zp 0,zp 1,?_⟩
    intro u
    have h := congrFun zz u
    rw [coordinates,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ,
      AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero] at h
    change z 0*V (Id 0) u+z 1*V (Id 1) u=0 at h
    rwa [e0,e1] at h
  obtain ⟨r,rp,opp⟩ := positive_pair_ratio cancel
  have eq := funext (fun a=>awgn_add_eq_zero_negative _ _ (opp a))
  obtain ⟨H,oldG,qd,⟨R0⟩⟩ := B.rank_three_opposed_pair_prepared_entry P i j k ij ki kj iz jz r rp eq K0 sp y yl
  exact R0.opposed_two_guard_all_routes_closed oldG ki kj rank hb qd iz jz r rp opp K0 sp yl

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
