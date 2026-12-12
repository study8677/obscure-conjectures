import AWGNFourteenthFivePairSelectors
import AWGNTenthActualFourPairsEnergy
import AWGNPhysicalCenteredSimplexPacketSevenResidual
import AWGNThreePairsOneRegularTwoLanesClosed
import AWGNFivePairsOneRegularOpposedHalfplaneSevenResidual
import AWGNDualCenteredPhysicalSimplexOpposedRecycledSevenResidual
import AWGNOpposedProbedMergeUnderSingletonGuardSevenResidual

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent)
open AwgnBisection (StrictSteps)
open AwgnFieldToolkit (le_of_lt)

set_option maxHeartbeats 22000000 in
theorem FivePairsOneRegularMultiMacroPacketSevenResidual.two_opposed_macs_recycled_first_merge {m n f : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    {A : Fin 5→Fin 2→CentroidBlock m} {F : Fin f→CentroidBlock m} {y : Fin f→Fin (n+7)→R}
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FivePairsOneRegularMultiMacroPacketSevenResidual base ω v A F y Z s K)
    (K0 : 0≤K) (sp : ∀ t,0<s t)
    (ag : ∀ i j,A i j∈base) (ai : ∀ i,Function.Injective (A i))
    (dis : ∀ i j,i≠j→∀ a b,A i a≠A j b)
    (fi : Function.Injective F) (fg : ∀ i,F i∈base) (fd : ∀ i j k,F i≠A j k)
    (az : ∀ i j,ω (A i j)=0) (ep : ∀ i,0<dot (v (A i 0)) (v (A i 0)))
    (l : Fin 5→Fin 2→R) (lp : ∀ i j,0<l i j)
    (lz : ∀ i,coordinates (fun j=>v (A i j)) (l i)=(fun _=>0))
    (D : CentroidBlock m) (dg : D∈base) (dz : ω D=0) (dp : 0<dot (v D) (v D))
    (da : ∀ i j,D≠A i j) (df : ∀ i,D≠F i)
    (EI : CoordinateIndependent (fun i=>v (A i 1)))
    (DE : ∀ i,dot (v (A i 1)) (v D)=0)
    (pairOr : ∀ i j,i≠j→dot (v (A i 1)) (v (A j 1))=0)
    (r t : Fin 5) (rt : r≠t)
    (rz : (P.pk r).weight=0) (tz : (P.pk t).weight=0) (kp : ∀ k,k≠r→k≠t→0<(P.pk k).weight)
    (ab : OpposedNormalRays (P.pk t).val (P.pk r).val) :
    let M : Fin 4→CentroidBlock m := Fin.addCases (m:=2) (n:=2) (motive:=fun _=>CentroidBlock m) (A r) (A t)
    let ix := spare_three_of_fiveSevenResidual r t
    let B : Fin 3→Fin 2→CentroidBlock m := fun j=>A (ix j)
    let q := (P.pk t).val
    let E : Fin 3→Fin (n+7)→R := Fin.cases (motive:=fun _ : Fin 3=>Fin (n+7)→R) q
      (Fin.addCases (motive:=fun _=>Fin (n+7)→R) (fun i : Fin 1=>v (A r i.succ)) (fun i : Fin 1=>v (A t i.succ)))
    CoordinateIndependent E ∧ (∀ i,dot (E i) (v D)=0) ∧ ∃ σ,StrictSteps σ ∧ ∃ α : Nat→Fin 4→R,
      (∀ t i,0<α t i) ∧ (∀ t,finSum (α t)=1) ∧
      (∀ i j,RealConverges (fun t=>s (σ t)*s (σ t)*zeroSelfDeficit (fun l=>Z (σ t) (M l)) K i j*α t j/α t i) 0) ∧
      (∀ t i,dot (E i) (orthogonalResidual (P.W (σ t)) (P.frame.2.2.2.2.2.2.2.1 (σ t))
        (coordinates (fun j=>Z (σ t) (M j)) (α t)))=0) ∧
      (HasTargetDotEdges (4+f) (fun t=>Fin.cases (coordinates (fun j=>Z (σ t) (M j)) (α t))
        (Fin.addCases (m:=3) (fun i=>coordinates (fun j=>Z (σ t) (B i j)) ((P.pk (ix i)).α (σ t)))
          (fun i=>Z (σ t) (F i)))) ∨
      (∃ Q : Nat→Fin (n+7)→R,∃ c : R,∃ g : Nat→R,∃ Cal : Nat→Fin 3→Fin 4→R,
        0<c ∧ (∀ t,0<g t) ∧
        RealConverges (fun t=>g t/compactSiteWeight (fun _ : Fin 1=>Q t) 0) 0 ∧
        (∀ i,RealConverges (fun t=>s (σ t)/(g t*α t i)) 0) ∧
        (∀ i j,∃ B:R,0≤B ∧ ∃ N,∀ t,N≤t→realAbs (Cal t i j/(g t*α t j))≤B) ∧
        (∀ i j,RealConverges (fun t=>coordinates
          (fun l=>orthogonalResidual (P.W (σ t)) (P.frame.2.2.2.2.2.2.2.1 (σ t)) (Z (σ t) (M l))) (Cal t i) j) (E i j)) ∧
        RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Q t) 0) 0 ∧
        (∀ j,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Q t) 0*Q t j) (-(c*v D j))) ∧
        (∀ j,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Q t) 0*
          orthogonalResidual (P.W (σ t)) (P.frame.2.2.2.2.2.2.2.1 (σ t))
            (coordinates (fun j=>Z (σ t) (M j)) (α t)) j) (-(c*v D j))) ∧
        RelativeScoreTail (fun t=>dot (coordinates (fun j=>Z (σ t) (M j)) (α t)) (Z (σ t) D))
          (fun t=>dot (Q t) (Z (σ t) D)) K ∧ (∀ k,(P.pk (ix k)).val=(fun _=>0)) ∧ (∀ i,y i=(fun _=>0)))) := by
  intro U ix B q E
  have kr k : ix k≠r := (spare_three_of_five_validSevenResidual r t k rt).1
  have kt k : ix k≠t := (spare_three_of_five_validSevenResidual r t k rt).2
  have ixI : Function.Injective ix := fun i j h=>spare_three_of_five_injectiveSevenResidual r t i j rt h
  obtain ⟨QP,Qorth,_QD,Spa,bc0,fy⟩ :=
    P.opposed_pair_halfplane ag dis fg fi fd az l lp lz D dg dz dp da df EI DE r t rz tz ab
  classical
  let fc := fun i=>Classical.choose (fy i)
  have fc0 i : 0≤fc i := (Classical.choose_spec (fy i)).1
  have fcL i j : y i j= -(fc i*v D j) := (Classical.choose_spec (fy i)).2 j
  let pS := fun i=>simplex_covering_from_opposite_pair_sevenResidual (P.pk i) (P.c i) (P.op i)
  let good := fun D=>D∈base
  let side : Fin 2→Fin (n+7)→R := Fin.cases (v (A r 1)) (fun _ : Fin 1=>v (A t 1))
  have ex : E=Fin.cases q side := by
    funext i
    have h : ∀ i : Fin 3,i=0∨i=1∨i=2 := by decide
    rcases h i with a|a|a <;> subst i <;> rfl
  have vop i : 0<dot (v (A i 1)) (v (A i 1)) := by
    change 0<dot (v (A i 1)) (v (A i 1))
    have E : v (A i 1)=(fun j=>(-P.c i)*v (A i 0) j) := by funext j;rw [P.op];grind only
    rw [E,dot_scale_left_real,dot_scale_right_real]
    have H := AwgnFieldToolkit.mul_pos (AwgnFieldToolkit.mul_pos (P.cp i) (P.cp i)) (ep i)
    grind only
  have sideI : CoordinateIndependent side := independent_orthogonal_cons (v (A r 1)) _ (vop r)
    (one_row_independent_of_positive _ (vop t)) (fun _=>pairOr r t rt)
  have EInd : CoordinateIndependent E := by
    rw [ex]
    apply independent_orthogonal_cons q side QP sideI
    intro i
    exact Fin.cases (motive:=fun i=>dot q (side i)=0)
      ((dot_comm _ _).trans (Qorth r)) (fun _=>(dot_comm _ _).trans (Qorth t)) i
  have abI : Function.Injective U := fin_join_injective_disjoint (A r) (A t) (ai r) (ai t) (dis r t rt)
  have ug i : good (U i) := Fin.addCases (m:=2) (n:=2) (motive:=fun i=>good (U i))
    (fun j=>by simpa only [U,Fin.addCases_left] using ag r j)
    (fun j=>by simpa only [U,Fin.addCases_right] using ag t j) i
  have udis X (xr : ∀ j,X≠A r j) (xt : ∀ j,X≠A t j) i : X≠U i :=
    Fin.addCases (m:=2) (n:=2) (motive:=fun i=>X≠U i)
      (fun j=>by simpa only [U,Fin.addCases_left] using xr j)
      (fun j=>by simpa only [U,Fin.addCases_right] using xt j) i
  have rates i (z : (P.pk i).weight=0) :
      Nonempty (CenteredSimplexPhysicalRates P.W P.W0 Z P.o good (A i) s K P.H P.Q P.Sa P.Ga P.frame v (pS i)) :=
    physical_divergent_pair_centered_rates_sevenResidual P.W P.W0 P.WL Z P.o good (A i) (ag i) s K P.H P.Q P.Sa P.Ga P.frame
      v (P.pk i) z (P.c i) (P.cp i) (P.op i) (ep i) (fun j=>P.iv _ (ag i j))
  obtain ⟨RA⟩ := rates r rz
  obtain ⟨RB⟩ := rates t tz

  obtain ⟨ratio,rp,re⟩ := ab
  have rel j : (pS r).val j+ratio*(pS t).val j=0 := by
    change (P.pk r).val j+ratio*(P.pk t).val j=0
    rw [re]
    grind only
  obtain ⟨J,α,g,Cal,gp,αp,αm,αrate,αprobe,gL,sr,CR,CL⟩ := dual_centered_physical_simplex_opposed_recycled_sevenResidual
    P.W P.W0 P.WL Z P.o good s K P.H P.Q P.Sa P.Ga K0 sp P.frame
    (A r) (A t) (ag r) (ag t) abI v (pS r) (pS t) RA RB ratio rp rel rz tz EInd
  let ρ := fun t=>t+J
  have ρs : StrictSteps ρ := fun t=>Nat.add_lt_add_right (Nat.lt_succ_self t) J
  let Lρ := fun (f : Nat→R) (x : R) (h : RealConverges f x)=>limit_along_strict_steps f x h ρ ρs
  let fρ := physical_mixed_frame_along_strict_steps Z P.W P.o good s K P.H P.Q P.Sa P.Ga ρ ρs P.frame
  let Cρ := fun k=>(P.pk (ix k)).rebase ρ ρs
  let bc := fun k=>Classical.choose (bc0 (ix k) (kr k) (kt k))
  have bcp k := (Classical.choose_spec (bc0 (ix k) (kr k) (kt k))).1
  have bcL k := (Classical.choose_spec (bc0 (ix k) (kr k) (kt k))).2
  have Span x (xW : ∀ i,dot (P.W0 i) x=0) (xE : ∀ i,dot (E i) x=0)
      (xB : ∀ i j,dot (v (B i j)) x=0) (xD : dot x (v D)≤0) :
      ∃ c:R,0≤c ∧ ∀ j,x j= -(c*v D j) := by
    refine Spa x xW ?_ (xE 0) xD
    intro i
    rcases spare_three_of_five_coversSevenResidual r t i rt with h|h|⟨k,h⟩
    · rw [h]; exact xE 1
    · rw [h]; exact xE 2
    · rw [h]; exact xB k 1
  obtain ⟨δ,ds,phase⟩ := opposed_probed_merge_under_singleton_guard_sevenResidual (fun t=>P.W (ρ t)) P.W0
    (fun i j=>Lρ _ _ (P.WL i j)) (fun t=>Z (ρ t)) P.o good (fun t=>s (ρ t)) K P.H P.Q P.Sa P.Ga (fun t=>sp _) fρ
    U ug abI α αp αm αrate E B (fun k=>ag (ix k)) (fun k i=>udis _ (dis _ _ (kr k) i) (dis _ _ (kt k) i))
    (fun i j no=>dis _ _ (fun h=>no (ixI h))) v ω (fun k=>az (ix k)) (fun k=>l (ix k)) (fun k=>lp (ix k)) (fun k=>lz (ix k))
    Cρ F fg (fun i=>udis _ (fd i r) (fd i t)) (fun i k=>fd i (ix k)) fi
    D dg (udis _ (da r) (da t)) dz dp Span (fun k=>kp _ (kr k) (kt k))
    bc bcp bcL fc fc0
    (fun i j=>by rw [←fcL i j];exact Lρ _ _ (P.yf i j)) αprobe
    (fun D h=>Lρ _ _ (P.iw D h)) (fun D h j=>Lρ _ _ (P.iv D h j))
  let σ := fun t=>ρ (δ t)
  have ss := strict_steps_compose_sequences ρ δ ρs ds
  let Lδ := fun (Y : Nat→R) (x : R) (h : RealConverges Y x)=>limit_along_strict_steps Y x h δ ds
  have sz : (3+f)+1=4+f := by omega
  have ED i : dot (E i) (v D)=0 := by
    rw [ex]
    exact Fin.cases (motive:=fun i=>dot (Fin.cases q side i) (v D)=0) _QD
      (fun j=>Fin.cases (motive:=fun j=>dot (side j) (v D)=0) (DE r) (fun _=>DE t) j) i
  refine ⟨EInd,ED,σ,ss,(fun t=>α (δ t)),(fun t=>αp (δ t)),(fun t=>αm (δ t)),
    (fun i j=>Lδ _ _ (αrate i j)),(fun t=>αprobe (δ t)),?_⟩
  rcases phase with done | ⟨G,c,cp,WL,GL,glob,RS,bz,fz⟩
  · exact Or.inl (by simpa only [Cρ, PairCoveringCompactOnUniversalResidual.rebase,sz] using done)
  · have nz : ∃ j,-(c*v D j)≠0 := by
      classical
      by_cases N : ∃ j,-(c*v D j)≠0
      · exact N
      · exfalso
        have Z : v D=(fun _=>0) := by
          funext j
          have eq : -(c*v D j)=0 := Classical.byContradiction (fun h=>N ⟨j,h⟩)
          have h := AwgnFieldToolkit.div_mul_cancel (a:=(1:R)) (show c≠0 by grind only)
          have J := congrArg (fun x:R=>x*(1/c)) eq
          grind only
        rw [Z] at dp
        unfold dot at dp
        simp only [AwgnFieldToolkit.zero_mul,AwgnFieldProjection.finSum_zero] at dp
        grind only
    obtain ⟨j,nj⟩ := nz
    have gap := vanishing_to_nonzero_scale_ratio
      (fun t=>orthogonalResidual (P.W (σ t)) (P.frame.2.2.2.2.2.2.2.1 (σ t))
        (coordinates (fun i=>Z (σ t) (U i)) (α (δ t))) j)
      (fun t=>g (δ t)) (fun t=>compactSiteWeight (fun _ : Fin 1=>G t) 0)
      _ nj (fun t=>compact_weight_positive _ _) (Lδ _ _ (gL j)) (glob j)
    have CR' i j : ∃ B:R,0≤B ∧ ∃ N,∀ t,N≤t→realAbs (Cal (δ t) i j/(g (δ t)*α (δ t) j))≤B := by
      obtain ⟨B,B0,N,h⟩ := CR i j
      exact ⟨B,B0,N,fun t ht=>h _ (Nat.le_trans ht (AwgnBisection.strict_steps_ge_id δ ds t))⟩
    refine Or.inr ⟨G,c,(fun t=>g (δ t)),(fun t=>Cal (δ t)),cp,(fun t=>gp _),gap,
      (fun i=>Lδ _ _ (sr i)),CR',(fun i j=>Lδ _ _ (CL i j)),WL,GL,glob,RS,?_ ,?_⟩
    · intro k
      funext j
      have Z := bz k
      change bc k=0 at Z
      calc
        (P.pk (ix k)).val j = -(bc k*v D j) := bcL k j
        _ = 0 := by rw [Z,AwgnFieldToolkit.zero_mul];grind only
    · intro i
      funext j
      rw [fcL,fz i,AwgnFieldToolkit.zero_mul]
      grind only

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
