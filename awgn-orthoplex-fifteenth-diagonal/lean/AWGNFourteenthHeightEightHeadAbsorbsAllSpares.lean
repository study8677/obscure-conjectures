import AWGNHistoryOneRetainedArbitraryHeadFinalLineSeven
import AWGNHistoryOneRetainedArbitraryHeadSeven
import AWGNActivatedSimplexHeadRetunePreservesHistorySeven
import AWGNFourteenthLowSomeGuardsInitialActivation
import AWGNTwoHistoryCompactAlignment

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates CoordinateIndependent joinVectors)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)


set_option maxHeartbeats 40000000 in
theorem LowSomeGuardsInitialActivationSevenResidual.height_eight_head_absorbs_all_spares_then_final_line {m n f h zc b : Nat} {base : List (CentroidBlock m)}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    {B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h} {i j : Fin B.q} {d : Fin zc→Fin B.b}
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    {P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l} {y : Fin f→Fin (n+7)→R}
    (H : LowSomeGuardsInitialActivationSevenResidual B i j d P y) (l : Fin b→Fin B.b) (li : Function.Injective l)
    (dl : ∀ k u,d k≠l u) (cross : ∀ k u,dot (v (B.D (d k))) (v (B.D (l u)))=0)
    (rank : B.k i+B.k j+zc+b=6)
    (σ : Nat→Nat) (ss : StrictSteps σ) (O : HistoricalCompactOn H.stage P.W0 ω v σ)
    (oz : O.weight=0) (c : Fin b→R) (cp : ∀ k,0<c k)
    (anti : O.val=(fun j=> -(coordinates (fun k=>v (B.D (l k))) c j)))
    (eY : ∀ k f,dot (v (B.D (l k))) (y f)=0)
    (eJ : ∀ k,dot (v (B.D (l k))) (P.cov j).pk.val=0)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j)) :
    Nonempty (TwoMacroSubtargetWitness base Z B.F (f+1)) ∨ OneMacroTerminalSevenResidual base Z B.F (f+1) := by
  classical
  let x := O.val
  let D := O.block
  have mass : coordSize x=1 := by have h:=O.mass;rw [oz,AwgnFieldToolkit.zero_add] at h;exact h
  have wL := oz ▸ O.limW
  have xL := O.limV
  have xG := O.global
  let ρ := fun t=>H.stage.σ (σ t)
  let A := B.activatesSomeSites i d
  let E := B.activatesSomeProbes i d
  let U := fun t=>coordinates (fun u=>Z (ρ t) (A u)) (H.stage.θ (σ t))
  let pr := fun t=>orthogonalResidual (fun u=>P.W (ρ t) (D.p u)) (D.hp t) (U t)
  let w := fun t=>compactSiteWeight (fun _ : Fin 1=>pr t) 0
  let C1 := fun k=>B.D (l k)
  let V := fun k=>v (C1 k)
  let M := Fin.addCases (motive:=fun _=>CentroidBlock m) A C1
  let T := joinVectors E V
  let good := fun D=>D∈base
  have rs : StrictSteps ρ := strict_steps_compose_sequences H.stage.σ σ H.stage.ss ss
  let Lρ := fun (u : Nat→R) (c : R) (P : RealConverges u c)=>limit_along_strict_steps u c P ρ rs
  let gD := fun t k=>compactSiteWeight (fun _ : Fin 1=>Z t (C1 k)) 0
  have gL k : RealConverges (fun t=>gD t k) 0 := B.dz (l k) ▸ P.iw _ (B.dm (l k))
  have Ee a k : dot (E a) (V k)=0 := H.pD (l k) (fun u=>dl u k) a (fun u=>cross u k)
  have xn : ∃ j,x j≠0 := by
    apply Classical.byContradiction
    intro no
    have E : x=(fun _=>0) := funext (fun j=>Classical.byContradiction (fun nz=>no ⟨j,nz⟩))
    rw [E] at mass
    simp [coordSize,realAbs,AwgnFieldProjection.finSum_zero] at mass
    grind only
  have VI : CoordinateIndependent V := independent_injective_owner_subframe _ B.dd l (fun _ _ h=>li h)
  have CI : Function.Injective C1 := fun _ _ h=>li (B.di h)
  have EI : CoordinateIndependent T := AwgnFieldProjection.independent_orthogonal_join _ _ H.pInd VI Ee
  have geom := physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o good s K P.H P.Q P.S P.G P.frame
  have eW w k : dot (P.W0 w) (V k)=0 := geom.2.1 _ (B.dm (l k)) _ _ (fun _=>le_of_lt (compact_weight_positive _ _))
    (fun _=>compact_weight_profile_mass _ _) (P.iv _ (B.dm (l k))) w
  have TW k a : dot (P.W0 k) (T a)=0 := Fin.addCases (motive:=fun a=>dot (P.W0 k) (T a)=0)
    (fun a=>by simpa only [T,joinVectors,Fin.addCases_left] using H.pW k a)
    (fun a=>by simpa only [T,joinVectors,Fin.addCases_right] using eW k a) a
  have CA k a : C1 k≠A a := H.ddis (l k) (fun u=>dl u k) a
  have Mm a : M a∈base := Fin.addCases (motive:=fun a=>M a∈base)
    (fun a=>by simpa only [M,Fin.addCases_left] using H.mem a)
    (fun k=>by simpa only [M,Fin.addCases_right] using B.dm (l k)) a
  have Mi : Function.Injective M := fin_join_injective_disjoint A C1 H.inj CI (fun a k=>Ne.symm (CA k a))
  have Mf k a : B.F k≠M a := Fin.addCases (motive:=fun a=>B.F k≠M a)
    (fun a=>by simpa only [M,Fin.addCases_left] using H.fdis k a)
    (fun a=>by simpa only [M,Fin.addCases_right] using Ne.symm (B.df (l a) k)) a
  have Mj k a : B.A j k≠M a := Fin.addCases (motive:=fun a=>B.A j k≠M a)
    (fun a=>by simpa only [M,Fin.addCases_left] using H.jdis k a)
    (fun a=>by simpa only [M,Fin.addCases_right] using Ne.symm (B.da (l a) j k)) a
  have defic k := nested_fine_macro_deficit_limit U (fun t=>Z (ρ t) (C1 k)) pr (fun t=>Z (ρ t) (C1 k))
    w (fun t=>gD (ρ t) k) K x (V k) (fun _=>le_of_lt (compact_weight_positive _ _))
    (fun _=>le_of_lt (compact_weight_positive _ _)) wL (Lρ _ _ (gL k)) xL
    (fun j=>Lρ _ _ (P.iv _ (B.dm (l k)) j)) (D.external_relative _ (B.dm (l k)) (CA k))
  obtain ⟨_,stage,_⟩ := activated_simplex_head_retune_preserves_history_seven P.W P.W0 P.WL Z P.o good s K P.H P.Q P.S P.G
    K0 sp P.frame A H.mem H.inj E H.pInd H.pW H.stage σ ss w (fun _=>compact_weight_positive _ _) v ω C1
    (fun k=>B.dm (l k)) CA (fun k=>B.dz (l k)) VI CI Ee x xn c cp anti xG defic P.iw P.iv
  have pY a k : dot (T a) (y k)=0 := Fin.addCases (motive:=fun a=>dot (T a) (y k)=0)
    (fun a=>by simpa only [T,joinVectors,Fin.addCases_left] using H.pY a k)
    (fun a=>by simpa only [T,joinVectors,Fin.addCases_right,V] using eY a k) a
  have pJ a : dot (T a) (P.cov j).pk.val=0 := Fin.addCases (motive:=fun a=>dot (T a) (P.cov j).pk.val=0)
    (fun a=>by simpa only [T,joinVectors,Fin.addCases_left] using H.pJ a)
    (fun a=>by simpa only [T,joinVectors,Fin.addCases_right,V] using eJ a) a
  have pTail a k : dot (T a) (v (B.A j k))=0 := Fin.addCases (motive:=fun a=>dot (T a) (v (B.A j k))=0)
    (fun a=>by simpa only [T,joinVectors,Fin.addCases_left] using H.pTail a k)
    (fun a=>by simpa only [T,joinVectors,Fin.addCases_right,V,dot_comm] using B.ed j k (l a)) a
  have dim : ((B.k i+zc)+b)+B.k j=6 := by omega
  let C := B.A j
  let p := (P.cov j).pk
  let TT := fun a : Fin (B.k j)=>v (C a.succ)
  let N := joinVectors T TT
  have Ni : CoordinateIndependent N := AwgnFieldProjection.independent_orthogonal_join T TT EI
    (B.tail_independent j) (fun a b=>pTail a b.succ)
  have nw a b : dot (P.W0 a) (N b)=0 := Fin.addCases (motive:=fun b=>dot (P.W0 a) (N b)=0)
    (fun b=>by simpa only [N,joinVectors,Fin.addCases_left] using TW a b)
    (fun b=>by
      simp only [N,joinVectors,Fin.addCases_right,TT,C]
      exact geom.2.1 _ (B.am j b.succ) _ _ (fun _=>le_of_lt (compact_weight_positive _ _))
        (fun _=>compact_weight_profile_mass _ _) (P.iv _ (B.am j b.succ)) a) b
  have np a : dot (N a) p.val=0 := Fin.addCases (motive:=fun a=>dot (N a) p.val=0)
    (fun a=>by simpa only [N,joinVectors,Fin.addCases_left] using pJ a)
    (fun a=>by simpa only [N,TT,C,joinVectors,Fin.addCases_right] using p.Aval a.succ) a
  let geo := simplex_family_compact_pair_geometry (fun u=>B.k u+1) P.W P.W0 P.WL Z P.o good
    B.A B.am B.dis B.F B.fm B.fi B.fa s K P.H P.Q P.S P.G P.frame ω v B.az B.l B.lp B.lz
    (fun a : Fin (B.k j)=>⟨j,a.succ⟩) id (fun t=>Nat.lt_succ_self t) (fun i=>(P.cov i).pk) y yl P.iw P.iv
  have ny a l : dot (N a) (y l)=0 := Fin.addCases (motive:=fun a=>dot (N a) (y l)=0)
    (fun a=>by simpa only [N,joinVectors,Fin.addCases_left] using pY a l)
    (fun a=>by simpa only [N,TT,C,joinVectors,Fin.addCases_right] using geo.2.1 a (Fin.natAdd B.q l)) a
  have need (z : p.weight=0) :
      Nonempty (CenteredSimplexPhysicalRates P.W P.W0 Z P.o good C s K P.H P.Q P.S P.G P.frame v p) :=
    (P.cov j).centered P.WL P.frame (B.am j) z (B.lp j) (B.lm j) (B.lz j) (fun a=>P.iv _ (B.am j a))
  exact history_one_retained_final_line_arbitrary_head_seven P.W P.W0 P.WL Z P.o s K P.H P.Q P.S P.G K0 sp P.frame
    M (by omega) Mm Mi T stage C (B.am j) (B.ai j) Mj ω v (B.az j) (B.l j) (B.lp j) (B.lz j) p need
    B.F B.fm B.fi Mf (fun i=>B.fa i j) y yl dim Ni nw np ny P.iw P.iv

end AwgnCompletion
open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for a in ←Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do
          throwError m!"unexpected axiom {a} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
