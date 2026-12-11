import AWGNHistoryTwoRetainedGuardThreeSpace
import AWGNFourteenthOneGuardTwoRetainedFirstDispatch

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot joinVectors CoordinateIndependent)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 12500000 in
theorem FourteenthLowFamilyLabelsSevenResidual.one_guard_two_retained_secondary_three_space {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h) (i j k : Fin B.q) (jk : j≠k) (d l : Fin B.b) (dl : d≠l)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (sp : ∀ t,0<s t) (y : Fin f→Fin (n+7)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (sz : (B.k i+1)+(B.k j+B.k k)=4)
    (L : LowOneGuardInitialActivationSevenResidual B i j d P y)
    (kd : ∀ u l,B.A k u≠B.activatesOneSites i d l) :
    let T := fun a : Fin (B.k j)=>v (B.A j a.succ)
    let U := fun a : Fin (B.k k)=>v (B.A k a.succ)
    let E := B.activatesOneProbes i d
    let Q := joinVectors E (joinVectors T U)
    CoordinateIndependent Q →
    (∀ a b,dot (P.W0 a) (Q b)=0) → (∀ u a,dot (Q u) (y a)=0) →
    (∀ u,dot (Q u) (P.cov j).pk.val=0) → (∀ u,dot (Q u) (P.cov k).pk.val=0) →
    (∀ u,dot (Q u) (v (B.D l))=0) →
    Nonempty (DependentSizedSubtargetWitness 4 (fun D=>D∈base) Z B.F (f+1)) ∨
    ∃ σ : Nat→Nat,∃ _ss : StrictSteps σ,∃ X : HistoricalCompactOn L.stage P.W0 ω v σ,
      CompactThreeSpaceCircuit (Fin.addCases
        (Fin.cases X.val (Fin.cases (P.cov j).pk.val (fun _ : Fin 1=>(P.cov k).pk.val)))
        (Fin.addCases (fun _ : Fin 1=>v (B.D l)) y))
        (Fin.addCases (Fin.cases X.weight (Fin.cases (P.cov j).pk.weight (fun _ : Fin 1=>(P.cov k).pk.weight)))
          (Fin.addCases (fun _ : Fin 1=>(0:R)) (fun _ : Fin f=>1))) := by
  classical
  intro T U E Q qi qw qy qj qk qg
  obtain ⟨σ,ss,⟨X⟩⟩ := L.stage.compactOn_some P.WL L.mem L.inj sp ω v P.iw P.iv
  let M := joinVectors P.W0 Q
  have geom := physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame
  have Mi : CoordinateIndependent M := AwgnFieldProjection.independent_orthogonal_join _ _ geom.1 qi qw
  have len : n+4=n+((B.k i+1)+(B.k j+B.k k)) := by omega
  let N := fun a : Fin (n+4)=>M (Fin.cast len a)
  have Ni : CoordinateIndependent N := independent_rows_cast len M Mi
  have norm x (wx : ∀ a,dot (P.W0 a) x=0) (qx : ∀ a,dot (Q a) x=0) a : dot (N a) x=0 :=
    Fin.addCases (motive:=fun a=>dot (M a) x=0)
      (fun a=>by simpa only [M,joinVectors,Fin.addCases_left] using wx a)
      (fun a=>by simpa only [M,joinVectors,Fin.addCases_right] using qx a) (Fin.cast len a)
  have coreJ a : dot (v (B.A j a)) X.val=0 :=
    X.orthogonalPositiveCore (B.A j) (B.am j) (B.az j) L.jdis (B.l j) (B.lp j) (B.lz j) a
  have coreK a : dot (v (B.A k a)) X.val=0 :=
    X.orthogonalPositiveCore (B.A k) (B.am k) (B.az k) kd (B.l k) (B.lp k) (B.lz k) a
  have tail a : dot (joinVectors T U a) X.val=0 :=
    Fin.addCases (motive:=fun a=>dot (joinVectors T U a) X.val=0)
      (fun a=>by simpa only [joinVectors,Fin.addCases_left,T] using coreJ a.succ)
      (fun a=>by simpa only [joinVectors,Fin.addCases_right,U] using coreK a.succ) a
  have xq a : dot (Q a) X.val=0 :=
    Fin.addCases (motive:=fun a=>dot (Q a) X.val=0)
      (fun a=>by simpa only [Q,joinVectors,Fin.addCases_left] using X.orthE a)
      (fun a=>by simpa only [Q,joinVectors,Fin.addCases_right] using tail a) a
  have gs a : B.D l≠B.activatesOneSites i d a :=
    Fin.addCases (motive:=fun a=>B.D l≠B.activatesOneSites i d a)
      (fun a=>by simpa only [FourteenthLowFamilyLabelsSevenResidual.activatesOneSites,Fin.addCases_left] using B.da l i a)
      (fun _=>by simpa only [FourteenthLowFamilyLabelsSevenResidual.activatesOneSites,Fin.addCases_right] using fun e=>dl (B.di e.symm)) a
  have gw a : dot (P.W0 a) (v (B.D l))=0 := geom.2.1 _ (B.dm l) _ _
    (fun _=>AwgnFieldToolkit.le_of_lt (compact_weight_positive _ _))
    (fun _=>compact_weight_profile_mass _ _) (P.iv _ (B.dm l)) a
  have gn : ∃ a,v (B.D l) a≠0 := by
    apply Classical.byContradiction
    intro no
    have z : v (B.D l)=(fun _=>0) := funext (fun a=>Classical.byContradiction (fun e=>no ⟨a,e⟩))
    have ind : CoordinateIndependent (fun _ : Fin 1=>v (B.D l)) :=
      independent_injective_owner_subframe (fun d=>v (B.D d)) B.dd (fun _=>l) (fun _ _ _=>Subsingleton.elim _ _)
    rw [z] at ind
    have C := ind (fun _=>1) (fun j=>by simp only [AwgnFieldToolkit.mul_zero,AwgnFieldProjection.finSum_zero]) 0
    grind only
  rcases history_two_retained_guard_three_space L.stage σ ss X (P.cov j).pk (P.cov k).pk
    L.mem (B.am j) (B.am k) (fun a b=>Ne.symm (L.jdis b a)) (fun a b=>Ne.symm (kd b a))
    (B.dis j k jk) sp (B.D l) (B.dm l) gs (B.da l j) (B.da l k) (B.dz l) gn (P.iw _ (B.dm l)) (P.iv _ (B.dm l))
    B.F B.fm B.fi L.fdis (fun a b=>B.fa a j b) (fun a b=>B.fa a k b) (B.df l)
    y yl N Ni (norm _ X.orthW xq) (norm _ (P.cov j).pk.Wval qj) (norm _ (P.cov k).pk.Wval qk) (norm _ gw qg)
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
