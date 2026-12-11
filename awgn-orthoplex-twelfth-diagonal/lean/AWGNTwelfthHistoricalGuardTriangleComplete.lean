import AWGNAnyOrthogonalThreeFamilyFullSpanSix
import AWGNTwelfthHistoricalGuardTriangleExact
import AWGNStableGroupsAfterOpposedAndGuardSponsorSix
import AWGNCodimTwoThreeDivergenceRoutes
import AWGNTenthLastSecondaryTripleTerminalSixResidual
import AWGNTenthSecondaryMacrosSpareTerminalSixResidual
import AWGNTwelfthFirstMixedGuardHeadHistory
import AWGNNestedSharpFromActualRate

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent joinVectors)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 32000000 in
theorem FirstMixedGuardFamilyPacket.historical_guard_triangle_closes {m n f h : Nat} {base : List (CentroidBlock m)}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+6)→R}
    {B : TenthLowFamilyLabelsSixResidual (f:=f) base ω v h} {i j₀ : Fin B.q} {d : Fin B.b}
    {Z : Nat→CentroidBlock m→Fin (n+6)→R} {s : Nat→R} {K : R}
    {P : TenthVariableSimplexFrameSixResidual (fun D=>D∈base) Z s K B.A ω v B.l}
    {y : Fin f→Fin (n+6)→R} {H : LowOneGuardInitialActivationSixResidual B i j₀ d P y} {I₀ : Fin 2→Fin B.q}
    (R0 : FirstMixedGuardFamilyPacket H I₀) (j k : Fin B.q) (ji : j≠i) (ki : k≠i) (kj : k≠j) (rk : B.k i+1+B.k k=3) (pair : B.k j=1) (l : Fin B.b) (dl : d≠l)
    (dorth : dot (v (B.D d)) (v (B.D l))=0)
    (gz : dot (v (B.D d)) (P.cov j).pk.val=0)
    (Ωz : R0.Ω=0) (kz : (P.cov j).pk.weight=0) (tri : PositiveTripleCancellation R0.x (P.cov j).pk.val (v (B.D l)))
    (cInd : CoordinateIndependent (Fin.cases (P.cov j).pk.val (fun _ : Fin 1=>v (B.D l))))
    (K0 : 0≤K) (sp : ∀ t,0<s t) (yl : ∀ u a,RealConverges (fun t=>Z t (B.F u) a) (y u a))
    (k0 : (P.cov k).pk.val=(fun _=>0)) (y0 : ∀ a,y a=(fun _=>0)) :
    Nonempty (StableGroupTargetWitness 2 (fun D=>D∈base) Z B.F) := by
  classical
  let good := fun D=>D∈base
  let E := B.activatesOneProbes i d
  let c1 := (⟨0,B.kpos j⟩ : Fin (B.k j)).succ
  let q := (P.cov j).pk.val
  let e := v (B.D l)
  let Head := joinVectors E (Fin.cases q (Fin.cases (v (B.A j c1)) (fun _ : Fin 1=>e)))
  obtain ⟨bc,mg,mi,hI,hW,τ,ts,θ,tp,tm,rate,probe⟩ :=
    R0.calibrated_historical_guard_triangle j ji pair l dl dorth gz Ωz kz tri cInd K0 sp yl
  let M := entryJoin3 (B.activatesOneSites i d) (fun a=>B.A j (Fin.cast bc.symm a)) (fun _ : Fin 1=>B.D l)
  let tail := fun a : Fin (B.k k)=>v (B.A k a.succ)
  let Sτ := fun (u : Nat→R) (a : R) (h : RealConverges u a)=>limit_along_strict_steps u a h τ ts
  let Wτ := fun t=>P.W (τ t)
  let Zτ := fun t=>Z (τ t)
  let sτ := fun t=>s (τ t)
  let frτ := physical_mixed_frame_along_strict_steps Z P.W P.o good s K P.H P.Q P.S P.G τ ts P.frame
  have geo := physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o good s K P.H P.Q P.S P.G P.frame
  let pk := (P.cov k).pk
  have tailW i a : dot (P.W0 i) (tail a)=0 :=
    geo.2.1 _ (B.am k a.succ) _ _ (fun _=>le_of_lt (compact_weight_positive _ _))
      (fun _=>compact_weight_profile_mass _ _) (P.iv _ (B.am k a.succ)) i
  let tGeom := simplex_family_compact_pair_geometry (fun u=>B.k u+1) P.W P.W0 P.WL Z P.o good
    B.A B.am B.dis B.F B.fm B.fi B.fa s K P.H P.Q P.S P.G P.frame ω v B.az B.l B.lp B.lz
    (fun a : Fin (B.k k)=>⟨k,a.succ⟩) id (fun t=>Nat.lt_succ_self t) (fun j=>(P.cov j).pk) y yl P.iw P.iv
  have th a b : dot (Head a) (tail b)=0 := by
    refine Fin.addCases (motive:=fun a=>dot (Head a) (tail b)=0) ?_ ?_ a
    · intro a
      simp only [Head,joinVectors,Fin.addCases_left]
      refine Fin.addCases (motive:=fun a=>dot (E a) (tail b)=0) ?_ ?_ a
      · intro a
        simpa only [E,tail,TenthLowFamilyLabelsSixResidual.activatesOneProbes,joinVectors,Fin.addCases_left] using B.ao i k (Ne.symm ki) a.succ b.succ
      · intro _
        simpa only [E,tail,TenthLowFamilyLabelsSixResidual.activatesOneProbes,joinVectors,Fin.addCases_right,
          dot_comm (v (B.D d))] using B.ed k b.succ d
    · intro a
      simp only [Head,joinVectors,Fin.addCases_right]
      refine Fin.cases (motive:=fun a=>dot (Fin.cases q (Fin.cases (v (B.A j c1)) (fun _ : Fin 1=>e)) a) (tail b)=0) ?_ ?_ a
      · rw [Fin.cases_zero,dot_comm]
        simpa only [tail,q,Fin.addCases_left] using tGeom.2.1 b (Fin.castAdd f j)
      · intro a
        simp only [Fin.cases_succ]
        exact Fin.cases (motive:=fun a=>dot (Fin.cases (v (B.A j c1)) (fun _ : Fin 1=>e) a) (tail b)=0)
          (B.ao j k (Ne.symm kj) c1 b.succ) (fun _=>(dot_comm _ _).trans (B.ed k b.succ l)) a
  have Asep X (xi : ∀ a,X≠B.A i a) (xd : X≠B.D d) a : X≠B.activatesOneSites i d a :=
    Fin.addCases (motive:=fun a=>X≠B.activatesOneSites i d a)
      (fun a=>by simpa only [TenthLowFamilyLabelsSixResidual.activatesOneSites,Fin.addCases_left] using xi a)
      (fun _=>by simpa only [TenthLowFamilyLabelsSixResidual.activatesOneSites,Fin.addCases_right] using xd) a
  have msep X (xi : ∀ a,X≠B.A i a) (xj : ∀ a,X≠B.A j a) (xd : X≠B.D d) (xl : X≠B.D l) a :
      X≠M a := Fin.addCases (motive:=fun a=>X≠M a)
        (Fin.addCases (m:=(B.k i+1)+1) (n:=2) (motive:=fun a=>X≠M (Fin.castAdd 1 a))
          (fun a=>by simpa only [M,entryJoin3_left] using Asep X xi xd a)
          (fun a=>by simpa only [M,entryJoin3_middle] using xj (Fin.cast bc.symm a)))
        (fun _=>by simpa only [M,entryJoin3_right] using xl) a
  have ksep w a : B.A k w≠M a :=
    msep _ (B.dis k i ki w) (B.dis k j kj w) (Ne.symm (B.da d k w)) (Ne.symm (B.da l k w)) a
  have fsep j a : B.F j≠M a := msep _ (B.fa j i) (B.fa j _) (Ne.symm (B.df d j)) (Ne.symm (B.df l j)) a
  obtain ⟨_,o,loc,po,oi,co,_,oh⟩ := selected_union_owner_frame Wτ frτ.2.2.2.2.2.2.2.1 P.o M
    (fun u : Fin 0=>Fin.elim0 u) (fun u=>Fin.elim0 u)
  obtain ⟨σ,ss,Ω,x,wL,xL,_xG,xM,xW,xE,pol,D,eq⟩ :=
    compact_prepared_merge_without_opponent Wτ P.W0 (fun u a=>Sτ _ _ (P.WL u a)) Zτ P.o good sτ K P.H P.Q P.S P.G
      (fun t=>sp (τ t)) frτ M mg (fun _ _ h=>mi h) o loc oi po co oh θ tp tm rate Head v ω probe
      (fun D h=>Sτ _ _ (P.iw D h)) (fun D h a=>Sτ _ _ (P.iv D h a))
  have xK a : dot (v (B.A k a)) x=0 :=
    positive_dependency_polar_is_orthogonal (fun z=>v (B.A k z)) (B.l k) (B.lp k) (B.lz k) x
      (fun z=>pol _ (B.am k z) (ksep z) (B.az k z)) a
  have xz : x=(fun _=>0) :=
    any_orthogonal_three_family_full_span_six (by omega : (B.k i+1+3)+B.k k=6)
      P.W0 Head tail geo.1 hI (B.tail_independent k) hW tailW th x xW xE (fun a=>xK a.succ)
  have Ω1 : Ω=1 := by
    rw [xz] at xM
    simp [coordSize,realAbs,AwgnFieldProjection.finSum_zero] at xM
    grind only
  let υ := fun t=>τ (σ t)
  have us : StrictSteps υ := strict_steps_compose_sequences τ σ ts ss
  let Lu := fun (g : Nat→R) (a : R) (h : RealConverges g a)=>limit_along_strict_steps g a h υ us
  let ar : Fin 2→Nat := Fin.cases ((((B.k i+1)+1)+2)) (fun _=>B.k k)
  let atoms : (i : Fin 2)→Fin (ar i+1)→CentroidBlock m :=
    Fin.cases (motive:=fun i=>Fin (ar i+1)→CentroidBlock m) M (fun _=>B.A k)
  let α : Nat→(i : Fin 2)→Fin (ar i+1)→R := fun t=>
    Fin.cases (motive:=fun i=>Fin (ar i+1)→R) (θ (σ t)) (fun _=>pk.α (υ t))
  let prep : ∀ i,PreparedBlockCrossBudget (fun t=>P.W (υ t)) (fun t=>Z (υ t)) P.o good (fun t=>s (υ t)) K P.S
      (atoms i) (fun t=>α t i) := Fin.cases (motive:=fun i=>PreparedBlockCrossBudget _ _ _ _ _ _ _ (atoms i) (fun t=>α t i))
        D (fun _=>(pk.rebase υ us).asCrossBudget (fun t=>sp (υ t)))
  have mg0 a : ∀ j,good (atoms a j) := Fin.cases (motive:=fun a=>∀ j,good (atoms a j)) mg (fun _=>B.am k) a
  have fs a i : ∀ j,B.F a≠atoms i j :=
    Fin.cases (motive:=fun i=>∀ j,B.F a≠atoms i j) (fsep a) (fun _=>B.fa a k) i
  have se : ∀ i j,i≠j→∀ a b,atoms i a≠atoms j b := by
    intro i j
    refine Fin.cases (motive:=fun i=>i≠j→∀ a b,atoms i a≠atoms j b) ?_ ?_ i
    · exact Fin.cases (motive:=fun j=>0≠j→∀ a b,atoms 0 a≠atoms j b) (fun h=>(h rfl).elim)
        (fun _ _ a b=>Ne.symm (ksep b a)) j
    · intro i
      exact Fin.cases (motive:=fun j=>i.succ≠j→∀ a b,atoms i.succ a≠atoms j b)
        (fun _=>ksep) (fun j ne=>(ne (congrArg Fin.succ (Subsingleton.elim i j))).elim) j
  have αp t i : ∀ j,0≤α t i j := Fin.cases (motive:=fun i=>∀ j,0≤α t i j)
    (fun j=>le_of_lt (tp _ j)) (fun _ j=>le_of_lt (pk.ap _ j)) i
  have αm t i : finSum (α t i)=1 := Fin.cases (motive:=fun i=>finSum (α t i)=1) (tm _) (fun _=>pk.am _) i
  let Q := fun t i=>orthogonalResidual (fun l=>P.W (υ t) ((prep i).p l)) ((prep i).hp t)
      (coordinates (fun j=>Z (υ t) (atoms i j)) (α t i))
  have a0 j : RealConverges (fun t=>Q t 0 j) 0 := by
    have h := recovery_limit_when_weight_positive _ _ _ _ (show 0<Ω by rw [Ω1];grind only) wL (xL j)
    have zR : x j/Ω=0 := by rw [congrFun xz j,Ω1];grind only
    rw [zR] at h
    have eq0 t : Q t 0 j=(orthogonalResidual (fun a=>Wτ (σ t) (o a)) (oh (σ t))
      (coordinates (fun a=>Zτ (σ t) (M a)) (θ (σ t)))) j := congrFun (eq t) j
    simpa only [eq0] using h
  have kw : pk.weight=1 := by
    have h := pk.mass
    rw [k0] at h
    simp [coordSize,realAbs,AwgnFieldProjection.finSum_zero] at h
    grind only
  have b0 j : RealConverges (fun t=>Q t 1 j) 0 := by
    have L := recovery_limit_when_weight_positive _ _ _ _ (show 0<pk.weight by rw [kw];grind only) pk.weightL (pk.valL j)
    have zR : pk.val j/pk.weight=0 := by rw [congrFun k0 j,kw];grind only
    rw [zR] at L
    exact Lu _ _ L
  have zs i j : RealConverges (fun t=>Q t i j) 0 := Fin.cases (motive:=fun i=>RealConverges (fun t=>Q t i j) 0) (a0 j)
    (fun i=>by rw [show i=(0:Fin 1) from Subsingleton.elim _ _];exact b0 j) i
  have fy a j : RealConverges (fun t=>Z (υ t) (B.F a) j) 0 := by
    rw [←congrFun (y0 a) j]
    exact Lu _ _ (yl a j)
  have ed := prepared_block_family_limiting_nonnegative_target_edges (fun i=>ar i+1)
    (fun t=>P.W (υ t)) (fun t=>Z (υ t)) P.o good (fun t=>s (υ t)) K P.S (fun t=>sp (υ t)) atoms mg0 se α αp αm prep
    B.F B.fm fs (fun t i j ne=>P.frame.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 _ _ _ (B.fm i) (B.fm j) (fun h=>ne (B.fi h)))
    (fun _ _=>0) (fun _ _=>0) fy zs
    (fun i j _=>by
      have u (idx : Fin (2+f)) : Fin.addCases (fun (_ : Fin 2) (_ : Fin (n+6))=>(0:R))
          (fun (_ : Fin f) _=>0) idx=(fun _=>0) := Fin.addCases (motive:=fun idx=>Fin.addCases
            (fun (_ : Fin 2) (_ : Fin (n+6))=>(0:R)) (fun (_ : Fin f) _=>0) idx=(fun _=>0))
              (fun _=>by rw [Fin.addCases_left]) (fun _=>by rw [Fin.addCases_right]) idx
      dsimp only
      rw [u i,u j,AwgnFieldProjection.dot_zero_right]
      grind only)
  exact ⟨⟨υ,us,ar,atoms,mg0,se,(fun i j k=>Ne.symm (fs k i j)),α,αp,αm,ed⟩⟩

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
