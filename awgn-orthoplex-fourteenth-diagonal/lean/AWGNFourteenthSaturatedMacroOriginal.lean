import AWGNFourteenthSaturatedMacroState
import AWGNFourteenthSaturatedInitialGuardStep
import AWGNSimplexRegularFirstHistoryFive

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates joinVectors CoordinateIndependent)
open AwgnBisection (StrictSteps)
open AwgnFieldToolkit (le_of_lt)

section
variable {m n f h : Nat} {base : List (CentroidBlock m)} {ω : CentroidBlock m→R}
  {v : CentroidBlock m→Fin (n+7)→R} (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
  {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
  (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)

set_option maxHeartbeats 20000000 in
def SaturatedMacroAt.ofCover (K0 : 0≤K) (sp : ∀ t,0<s t) (i : Fin B.q) :
    SaturatedMacroAt B P id where
  a := B.k i
  e := B.k i
  A := B.A i
  E := fun b=>v (B.A i b.succ)
  ag := B.am i
  ai := B.ai i
  ei := B.tail_independent i
  ew := fun a b=>
    (physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame).2.1
      _ (B.am i b.succ) _ _ (fun _=>le_of_lt (compact_weight_positive _ _))
      (fun _=>compact_weight_profile_mass _ _) (P.iv _ (B.am i b.succ)) a
  α := (P.cov i).pk.α
  ap := fun t j=>le_of_lt ((P.cov i).pk.ap t j)
  am := (P.cov i).pk.am
  prep := (P.cov i).pk.asPrepared sp
  w := (P.cov i).pk.weight
  x := (P.cov i).pk.val
  mass := (P.cov i).pk.mass
  xw := (P.cov i).pk.Wval
  xe := fun a=>(P.cov i).pk.Aval a.succ
  lw := (P.cov i).pk.weightL
  lv := (P.cov i).pk.valL
  cross := by
    intro b u C Q L δ Y ξ es clk dis a
    exact Y.orthogonalPositiveCore (B.A i) (B.am i) (B.az i) dis (B.l i) (B.lp i) (B.lz i) a.succ
  advance := by
    intro χ hs r D Di da eg c cp wz opp
    let P' := P.rebase χ hs
    let G := fun d=>B.D (D d)
    let E := fun a : Fin (B.k i)=>v (B.A i a.succ)
    let U := joinVectors E (fun d=>v (G d))
    have di : Function.Injective G := fun _ _ e=>Di (B.di e)
    have gi : CoordinateIndependent (fun d=>v (G d)) := independent_injective_owner_subframe _ B.dd D Di
    have ui : CoordinateIndependent U := AwgnFieldProjection.independent_orthogonal_join _ _ (B.tail_independent i) gi eg
    have inj := fin_join_injective_disjoint (B.A i) G (B.ai i) di (fun a d=>Ne.symm (da d a))
    have geo := physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame
    have normal (C : CentroidBlock m) (cg : C∈base) a : dot (P.W0 a) (v C)=0 :=
      geo.2.1 _ cg _ _ (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>compact_weight_profile_mass _ _)
        (P.iv _ cg) a
    have uw a b : dot (P.W0 a) (U b)=0 := Fin.addCases (motive:=fun b=>dot (P.W0 a) (U b)=0)
      (fun b=>by simpa only [U,joinVectors,Fin.addCases_left,E] using normal _ (B.am i b.succ) a)
      (fun b=>by simpa only [U,joinVectors,Fin.addCases_right,G] using normal _ (B.dm (D b)) a) b
    obtain ⟨rate⟩ := (P'.cov i).centered P'.WL P'.frame (B.am i) wz (B.lp i) (B.lm i) (B.lz i)
      (fun u t=>P'.iv _ (B.am i u) t)
    obtain ⟨T⟩ := physical_simplex_first_regular_activation P'.W P'.W0 geo.1 P'.WL (fun t=>Z (χ t))
      P'.o (fun D=>D∈base) (fun t=>s (χ t)) K P'.H P'.Q P'.S P'.G P'.frame K0 (fun t=>sp (χ t))
      (B.A i) G (B.am i) (fun d=>B.dm (D d)) inj v (P'.cov i).pk wz rate 0 Fin.succ c cp opp ui uw
      (fun d=>P'.iv _ (B.dm (D d))) (fun d=>B.dz (D d) ▸ P'.iw _ (B.dm (D d))) da
    let L := T.unbaseSevenResidual (fr:=P.frame) χ hs
    have len : (B.k i+1)+r=(B.k i+r)+1 := by omega
    let L' := L.castSites len
    exact ⟨T.σ,T.ss,L',congrFun (L.castSites_schedule len)⟩

end

end AwgnCompletion
open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for ax in ←Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains ax do
          throwError m!"unexpected axiom {ax} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
