import AWGNFourteenthPureFourPairNonTripleRoutes
import AWGNFourteenthFourPairOpposedFullOnly
import AWGNOmitTwoFamilyIndices

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates CoordinateIndependent)
open AwgnBisection (StrictSteps)

def FourteenthLowFamilyLabelsSevenResidual.PureFourPairFinalCircuitRoutes
    {m n f h : Nat} {base : List (CentroidBlock m)} {ω : CentroidBlock m→R}
    {v : CentroidBlock m→Fin (n+7)→R} (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l) (y : Fin f→Fin (n+7)→R) : Prop :=
    (∃ (J : Fin 4→Fin B.q) (c : Fin 4→R), Function.Injective J ∧
      (∀ i,(P.cov (J i)).pk.weight=0) ∧ (∀ i,0<c i) ∧
      coordinates (fun i=>(P.cov (J i)).pk.val) c=(fun _=>0) ∧
      (∀ j,CoordinateIndependent (fun i=>(P.cov (J (omitFamilyIndex j i))).pk.val)) ∧
      (∀ i j,dot (P.cov (J i)).pk.val (y j)=0)) ∨
    ∃ (i j : Fin B.q) (I : Fin 2→Fin B.q), i≠j ∧ Function.Injective I ∧ (∀ k,I k≠i) ∧ (∀ k,I k≠j) ∧
      ∃ (H : FourteenthOpposedInitialBlendSevenResidual B i j P y) (R₀ : RankFourOpposedFamilyPacketSeven H I),
        R₀.FullActiveCircuit

set_option maxHeartbeats 15000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.pure_four_pair_final_routes
    {m n f h : Nat} {base : List (CentroidBlock m)} {ω : CentroidBlock m→R}
    {v : CentroidBlock m→Fin (n+7)→R} (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    (hq : B.q=4) (pp : ∀ i,B.k i=1)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+7)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (openCase : B.PureFourPairNonTripleRoutes P y) :
    Nonempty (ThreeGroupSizedSubtargetWitness (fun D=>D∈base) Z B.F (f+1)) ∨
    Nonempty (TwoMacroSubtargetWitness base Z B.F (f+1)) ∨ OneMacroTerminalSevenResidual base Z B.F (f+1) ∨
    B.PureFourPairFinalCircuitRoutes P y := by
  obtain ⟨a,J,c,hs,Ji,Jz,cp,cz,bas,orth⟩ := openCase
  rcases hs with rfl|rfl
  · let i := J 0
    let j := J 1
    have ij : i≠j := fun e=>(by decide : (0:Fin 2)≠1) (Ji e)
    let r := c 1/c 0
    have rp : 0<r := (dual_positive_quantities_nonzero _ _ (cp 1) (cp 0)).2.2.2
    have old u : (P.cov i).pk.val u+r*(P.cov j).pk.val u=0 := by
      have h := congrFun cz u
      rw [awgn_coordinates_two] at h
      have h' := awgn_normalize_quad (c 0) (c 1) 0 0 ((P.cov i).pk.val u) ((P.cov j).pk.val u) 0 0 (cp 0)
        (by simpa only [i,j,AwgnFieldToolkit.zero_mul,AwgnFieldToolkit.add_zero] using h)
      simpa only [r,AwgnFieldToolkit.mul_zero,AwgnFieldToolkit.add_zero] using h'
    obtain ⟨H⟩ := B.pair_opposed_initial_blend i j ij P (Jz 0) (Jz 1) r rp old K0 sp y yl
    let i₀ := Fin.cast hq i
    let j₀ := Fin.cast hq j
    have i₀j₀ : i₀≠j₀ := fun e=>ij (Fin.ext (congrArg (fun u : Fin 4=>u.val) e))
    let k₀ := omitTwoFamilyIndices (q:=2) i₀ j₀ i₀j₀
    let I := fun u=>Fin.cast hq.symm (k₀ u)
    have ii : Function.Injective I := fun u v e=>omitTwoFamilyIndices_inj i₀ j₀ i₀j₀
      (Fin.ext (congrArg (fun u : Fin B.q=>u.val) e))
    have ni u : I u≠i := fun e=>omitTwoFamilyIndices_left i₀ j₀ i₀j₀ u (Fin.ext (congrArg (fun u : Fin B.q=>u.val) e))
    have nj u : I u≠j := fun e=>omitTwoFamilyIndices_right i₀ j₀ i₀j₀ u (Fin.ext (congrArg (fun u : Fin B.q=>u.val) e))
    obtain ⟨R₀⟩ := H.rank_four_family_first_packet_seven I ni nj sp
    rcases R₀.second_plane_full_active_or_closed ij ii ni nj (by simp only [pp]) (Jz 0) (Jz 1) r rp old K0 sp yl with a|b|c|d
    · exact Or.inl a
    · exact Or.inr (Or.inl b)
    · exact Or.inr (Or.inr (Or.inl c))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨i,j,I,ij,ii,ni,nj,H,R₀,d⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨J,c,Ji,Jz,cp,cz,bas,orth⟩)))

end AwgnCompletion
open Lean in
run_cmd do
  let env := (←getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for a in ←Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do
          throwError m!"unexpected axiom {a} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
