import AWGNHistoryTwoRetainedPlane

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot joinVectors CoordinateIndependent)
open AwgnBisection (StrictSteps)

def ActivatedSimplexGuards.castSites {m n d a b e : Nat}
    {W : Nat→Fin n→Fin d→R} {Z : Nat→CentroidBlock m→Fin d→R}
    {o : Fin n→CentroidBlock m} {good : CentroidBlock m→Prop} {s : Nat→R}
    {K H Q S G : R} {fr : PhysicalMixedFrameTail Z W o good s K H Q S G}
    {A : Fin a→CentroidBlock m} {E : Fin e→Fin d→R}
    (L : ActivatedSimplexGuards W Z o good s K H Q S G fr A E) (eq : a=b) :
    ActivatedSimplexGuards W Z o good s K H Q S G fr (fun i : Fin b=>A (Fin.cast eq.symm i)) E := by
  cases eq
  exact L

theorem FourteenthLowFamilyLabelsSevenResidual.allSitesSuccLen {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h) (i : Fin B.q) :
    (B.k i+1)+B.b=(B.k i+B.b)+1 := by omega

set_option maxHeartbeats 12500000 in
theorem FourteenthLowFamilyLabelsSevenResidual.both_guards_secondary_plane {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h) (i j k : Fin B.q) (jk : j≠k)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (sp : ∀ t,0<s t) (y : Fin f→Fin (n+7)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (sz : (B.k i+B.b)+(B.k j+B.k k)=5)
    (L : LowAllGuardsInitialActivationSevenResidual B i j P y)
    (kd : ∀ u l,B.A k u≠B.activatesAllSites i l) :
    let T := fun a : Fin (B.k j)=>v (B.A j a.succ)
    let U := fun a : Fin (B.k k)=>v (B.A k a.succ)
    let E := B.activatesAllProbes i
    let Q := joinVectors E (joinVectors T U)
    CoordinateIndependent Q →
    (∀ a b,dot (P.W0 a) (Q b)=0) → (∀ u a,dot (Q u) (y a)=0) →
    (∀ u,dot (Q u) (P.cov j).pk.val=0) → (∀ u,dot (Q u) (P.cov k).pk.val=0) →
    let L' := L.stage.castSites (B.allSitesSuccLen i)
    Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z B.F (f+1)) ∨
    ∃ σ : Nat→Nat,∃ _ss : StrictSteps σ,∃ X : HistoricalCompactOn L' P.W0 ω v σ,
      ThreeGuardPlaneCircuit (Fin.cases X.val (Fin.cases (P.cov j).pk.val (fun _ : Fin 1=>(P.cov k).pk.val)))
        (Fin.cases X.weight (Fin.cases (P.cov j).pk.weight (fun _ : Fin 1=>(P.cov k).pk.weight))) y := by
  intro T U E Q qi qw qy qj qk L'
  let cast (j : Fin ((B.k i+B.b)+1)) := Fin.cast (B.allSitesSuccLen i).symm j
  have ag a : B.activatesAllSites i (cast a)∈base := L.mem _
  have ai : Function.Injective (fun a=>B.activatesAllSites i (cast a)) := by
    intro a b eq
    exact Fin.ext (congrArg (fun z : Fin ((B.k i+1)+B.b)=>z.val) (L.inj eq))
  obtain ⟨σ,ss,⟨X⟩⟩ := L'.compactOn_some P.WL ag ai sp ω v P.iw P.iv
  let M := joinVectors P.W0 Q
  have geom := physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame
  have Mi : CoordinateIndependent M := AwgnFieldProjection.independent_orthogonal_join _ _ geom.1 qi qw
  have len : n+5=n+((B.k i+B.b)+(B.k j+B.k k)) := by omega
  let N := fun a : Fin (n+5)=>M (Fin.cast len a)
  have Ni : CoordinateIndependent N := independent_rows_cast len M Mi
  have norm x (wx : ∀ a,dot (P.W0 a) x=0) (qx : ∀ a,dot (Q a) x=0) a : dot (N a) x=0 :=
    Fin.addCases (motive:=fun a=>dot (M a) x=0)
      (fun a=>by simpa only [M,joinVectors,Fin.addCases_left] using wx a)
      (fun a=>by simpa only [M,joinVectors,Fin.addCases_right] using qx a) (Fin.cast len a)
  have coreJ a : dot (v (B.A j a)) X.val=0 :=
    X.orthogonalPositiveCore (B.A j) (B.am j) (B.az j) (fun a b=>L.jdis a (cast b)) (B.l j) (B.lp j) (B.lz j) a
  have coreK a : dot (v (B.A k a)) X.val=0 :=
    X.orthogonalPositiveCore (B.A k) (B.am k) (B.az k) (fun a b=>kd a (cast b)) (B.l k) (B.lp k) (B.lz k) a
  have tail a : dot (joinVectors T U a) X.val=0 :=
    Fin.addCases (motive:=fun a=>dot (joinVectors T U a) X.val=0)
      (fun a=>by simpa only [joinVectors,Fin.addCases_left,T] using coreJ a.succ)
      (fun a=>by simpa only [joinVectors,Fin.addCases_right,U] using coreK a.succ) a
  have xq a : dot (Q a) X.val=0 :=
    Fin.addCases (motive:=fun a=>dot (Q a) X.val=0)
      (fun a=>by simpa only [Q,joinVectors,Fin.addCases_left] using X.orthE a)
      (fun a=>by simpa only [Q,joinVectors,Fin.addCases_right] using tail a) a
  rcases history_two_retained_plane L' σ ss X (P.cov j).pk (P.cov k).pk
    ag (B.am j) (B.am k) (fun a b=>Ne.symm (L.jdis b (cast a))) (fun a b=>Ne.symm (kd b (cast a)))
    (B.dis j k jk) sp B.F B.fm B.fi (fun a b=>L.fdis a (cast b)) (fun a b=>B.fa a j b) (fun a b=>B.fa a k b)
    y yl N Ni (norm _ X.orthW xq) (norm _ (P.cov j).pk.Wval qj) (norm _ (P.cov k).pk.Wval qk)
    (fun a b=>norm _ (fun t=>geom.2.2 _ (B.fm a) _ (yl a) t) (fun u=>qy u a) b) with direct|circ
  · exact Or.inl direct
  · exact Or.inr ⟨σ,ss,X,circ⟩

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
