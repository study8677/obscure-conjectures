import AWGNFourteenthPureTripleTwoSparesTerminal

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (coordinates)

set_option maxHeartbeats 10000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.pure_triple_three_pairs_two_guard_dispatch {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    (hb : B.b=2) (pp : ∀ i,B.k i=1)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (K0 : 0≤K) (sp : ∀ t,0<s t)
    (y : Fin f→Fin (n+7)→R) (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j)) :
    let V : Fin (B.q+(B.b+f))→Fin (n+7)→R :=
      Fin.addCases (fun i=>(P.cov i).pk.val) (Fin.addCases (fun i=>v (B.D i)) y)
    let g : Fin (B.q+(B.b+f))→R :=
      Fin.addCases (fun i=>(P.cov i).pk.weight) (Fin.addCases (fun _ : Fin B.b=>(0:R)) (fun _ : Fin f=>1))
    ∀ (I : Fin 3→Fin (B.q+(B.b+f))) (c : Fin 3→R),
      Function.Injective I → (∀ i,g (I i)=0) → (∀ i,0<c i) →
      coordinates (fun i=>V (I i)) c=(fun _=>0) →
      (∀ i,∃ k,I i=Fin.castAdd (B.b+f) k) →
      OneMacroTerminalSevenResidual base Z B.F (f+1) := by
  intro V g I c Ii Iz cp cz sel
  let J i := Classical.choose (sel i)
  have jt i : I i=Fin.castAdd (B.b+f) (J i) := Classical.choose_spec (sel i)
  have ji : Function.Injective J := fun i j e=>Ii ((jt i).trans ((congrArg (Fin.castAdd (B.b+f)) e).trans (jt j).symm))
  have jz i : (P.cov (J i)).pk.weight=0 := by simpa only [jt,g,Fin.addCases_left] using Iz i
  have jc : coordinates (fun i=>(P.cov (J i)).pk.val) c=(fun _=>0) := by simpa only [jt,V,Fin.addCases_left] using cz
  exact B.rank_three_pure_triple_with_two_spares_terminal P J ji jz c cp jc
    (by rw [pp,pp,pp]) hb K0 sp y yl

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
