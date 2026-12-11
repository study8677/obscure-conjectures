import AWGNFourteenthRankFourOpposedFirstCompact
import AWGNPreparedFamilyRelativeScores
import AWGNPostMergeRankOneAllRoutesSeven

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent joinVectors)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

structure RankThreeOpposedTwoGuardPacketSeven {m n f h : Nat} {base : List (CentroidBlock m)}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    {B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h} {i j : Fin B.q}
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    {P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l}
    {y : Fin f→Fin (n+7)→R} (H : FourteenthOpposedInitialBlendSevenResidual B i j P y) (I : Fin 1→Fin B.q) where
  σ : Nat→Nat
  ss : StrictSteps σ
  head : PreparedBlockCrossBudget (fun t=>P.W (σ t+H.J)) (fun t=>Z (σ t+H.J)) P.o
    (fun D=>D∈base) (fun t=>s (σ t+H.J)) K P.S (B.opposedSites i j) (fun t=>H.α (σ t))
  Ω : R
  x : Fin (n+7)→R
  mass : Ω+coordSize x=1
  wL : RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>orthogonalResidual
    (fun u=>P.W (σ t+H.J) (head.p u)) (head.hp t)
    (coordinates (fun u=>Z (σ t+H.J) (B.opposedSites i j u)) (H.α (σ t)))) 0) Ω
  xL : ∀ a,RealConverges (fun t=>
    let Q := orthogonalResidual (fun u=>P.W (σ t+H.J) (head.p u)) (head.hp t)
      (coordinates (fun u=>Z (σ t+H.J) (B.opposedSites i j u)) (H.α (σ t)))
    compactSiteWeight (fun _ : Fin 1=>Q) 0*Q a) (x a)
  xG : ∀ a,RealConverges (fun t=>
    let U := coordinates (fun u=>Z (σ t+H.J) (B.opposedSites i j u)) (H.α (σ t))
    let Q := orthogonalResidual (fun u=>P.W (σ t+H.J) (head.p u)) (head.hp t) U
    compactSiteWeight (fun _ : Fin 1=>Q) 0*
      orthogonalResidual (P.W (σ t+H.J)) (P.frame.2.2.2.2.2.2.2.1 (σ t+H.J)) U a) (x a)
  xW : ∀ u,dot (P.W0 u) x=0
  xE : ∀ u,dot (B.opposedProbes i j (P.cov j).pk.val u) x=0
  xD : ∀ d,dot (v (B.D d)) x≤0
  xB : ∀ u a,dot (v (B.A (I u) a)) x=0

set_option maxHeartbeats 16000000 in
theorem FourteenthOpposedInitialBlendSevenResidual.rank_three_opposed_two_guard_first_packet {m n f h : Nat} {base : List (CentroidBlock m)}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    {B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h} {i j : Fin B.q}
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    {P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l}
    {y : Fin f→Fin (n+7)→R} (H : FourteenthOpposedInitialBlendSevenResidual B i j P y)
    (I : Fin 1→Fin B.q) (Ii : ∀ k,I k≠i) (Ij : ∀ k,I k≠j) (sp : ∀ t,0<s t) :
    Nonempty (RankThreeOpposedTwoGuardPacketSeven H I) := by
  let good := fun D=>D∈base
  let A := B.opposedSites i j
  let E := B.opposedProbes i j (P.cov j).pk.val
  let τ := fun t=>t+H.J
  have ts : StrictSteps τ := fun t=>Nat.add_lt_add_right (Nat.lt_succ_self t) H.J
  let Lτ := fun (U : Nat→R) (a : R) (L : RealConverges U a)=>limit_along_strict_steps U a L τ ts
  let Wτ := fun t=>P.W (τ t)
  let Zτ := fun t=>Z (τ t)
  let sτ := fun t=>s (τ t)
  let fr := physical_mixed_frame_along_strict_steps Z P.W P.o good s K P.H P.Q P.S P.G τ ts P.frame
  obtain ⟨_,o,loc,po,oi,co,_,oh⟩ := selected_union_owner_frame Wτ fr.2.2.2.2.2.2.2.1 P.o A
    (fun u : Fin 0=>Fin.elim0 u) (fun u=>Fin.elim0 u)
  obtain ⟨σ,ss,Ω,x,wL,xL,xG,xM,xW,xE,pol,D,eq⟩ :=
    compact_prepared_merge_without_opponent Wτ P.W0 (fun u a=>Lτ _ _ (P.WL u a)) Zτ P.o good sτ K P.H P.Q P.S P.G
      (fun t=>sp (τ t)) fr A H.mem (fun _ _ h=>H.inj h) o loc oi po co oh H.α H.pos H.mass H.rate
      E v ω H.probe (fun D h=>Lτ _ _ (P.iw D h)) (fun D h a=>Lτ _ _ (P.iv D h a))
  let ρ := fun t=>τ (σ t)
  let pr := fun t=>orthogonalResidual (fun u=>P.W (ρ t) (D.p u)) (D.hp t)
    (coordinates (fun u=>Z (ρ t) (A u)) (H.α (σ t)))
  let pr' := fun t=>orthogonalResidual (fun u=>Wτ (σ t) (o u)) (oh (σ t))
    (coordinates (fun u=>Zτ (σ t) (A u)) (H.α (σ t)))
  have Pq : pr=pr' := funext eq
  have dis u a b : B.A (I u) a≠A b := by
    refine Fin.addCases (motive:=fun b=>B.A (I u) a≠A b) ?_ ?_ b
    · intro k;simpa only [A,FourteenthLowFamilyLabelsSevenResidual.opposedSites,Fin.addCases_left] using B.dis (I u) i (Ii u) a k
    · intro k;simpa only [A,FourteenthLowFamilyLabelsSevenResidual.opposedSites,Fin.addCases_right] using B.dis (I u) j (Ij u) a k
  have xB u a : dot (v (B.A (I u) a)) x=0 :=
    positive_dependency_polar_is_orthogonal (fun z=>v (B.A (I u) z)) (B.l (I u)) (B.lp (I u)) (B.lz (I u)) x
      (fun z=>pol _ (B.am (I u) z) (dis u z) (B.az (I u) z)) a
  have xD d : dot (v (B.D d)) x≤0 := by
    apply pol _ (B.dm d) _ (B.dz d)
    intro u
    refine Fin.addCases (motive:=fun u=>B.D d≠A u) ?_ ?_ u
    · intro u;simpa only [A,FourteenthLowFamilyLabelsSevenResidual.opposedSites,Fin.addCases_left] using B.da d i u
    · intro u;simpa only [A,FourteenthLowFamilyLabelsSevenResidual.opposedSites,Fin.addCases_right] using B.da d j u
  refine ⟨⟨σ,ss,D,Ω,x,xM,?_,?_,?_,xW,xE,xD,xB⟩⟩
  · change RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>pr t) 0) Ω
    rw [Pq]
    exact wL
  · intro a
    change RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>pr t) 0*pr t a) (x a)
    rw [Pq]
    exact xL a
  · intro a
    change RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>pr t) 0*_) (x a)
    rw [Pq]
    exact xG a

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
