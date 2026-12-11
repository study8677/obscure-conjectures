import AWGNTenthLowOneGuardInitialActivationSixResidual
import AWGNTwelfthRankFourOpposedGuardPacket
import AWGNStableGroupWitnessFromHead
import AWGNSecondRetuneFromActualRates
import AWGNSimplexFamilyMergedTargetEdgesFiveSixResidual
import AWGNAnyOrthogonalThreeFamilyFullSpanSix
import AWGNCenteredSimplexRatesRebase

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent joinVectors)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 20000000 in
theorem RankFourOpposedGuardPacket.head_absorbs_guard {m n f h : Nat} {base : List (CentroidBlock m)}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+6)→R}
    {B : TenthLowFamilyLabelsSixResidual (f:=f) base ω v h} {i j : Fin B.q}
    {Z : Nat→CentroidBlock m→Fin (n+6)→R} {s : Nat→R} {K : R}
    {P : TenthVariableSimplexFrameSixResidual (fun D=>D∈base) Z s K B.A ω v B.l}
    {y : Fin f→Fin (n+6)→R} {H : TenthOpposedInitialBlendSixResidual B i j P y} {k : Fin B.q} {d : Fin B.b}
    (R0 : RankFourOpposedGuardPacket H (fun _=>k) d) (ki : k≠i) (kj : k≠j)
    (rank : (B.k i+B.k j)+B.k k=4) (dp : 0<dot (v (B.D d)) (v (B.D d)))
    (qd : dot (P.cov j).pk.val (v (B.D d))=0)
    (sp : ∀ t,0<s t) (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (wz : R0.Ω=0) (c : R) (cp : 0<c) (opp : R0.x=(fun a=> -(c*v (B.D d) a))) :
    let ρ := fun t=>R0.σ t+H.J
    let U := fun t=>coordinates (fun a=>Z (ρ t) (B.opposedSites i j a)) (H.α (R0.σ t))
    let _Q := fun t=>orthogonalResidual (fun a=>P.W (ρ t) (R0.head.p a)) (R0.head.hp t) (U t)
    (∀ a,RealConverges (fun t=>orthogonalResidual (fun u=>P.W (ρ t) ((P.cov k).pk.p u)) ((P.cov k).pk.h (ρ t))
      (coordinates (fun u=>Z (ρ t) (B.A k u)) ((P.cov k).pk.α (ρ t))) a) 0) →
    (∀ u a,RealConverges (fun t=>Z (ρ t) (B.F u) a) 0) →
    Nonempty (StableGroupTargetWitness 2 (fun D=>D∈base) Z B.F) := by
  intro ρ U Q zero finite
  classical
  let good := fun D=>D∈base
  let A := B.opposedSites i j
  let C := B.A k
  let D := v (B.D d)
  let E := B.opposedProbes i j (P.cov j).pk.val
  have rs : StrictSteps ρ := fun t=>Nat.add_lt_add_right (R0.ss t) H.J
  let Lρ := fun (U : Nat→R) (a : R) (H : RealConverges U a)=>limit_along_strict_steps U a H ρ rs
  let tail : Fin (B.k k)→Fin (n+6)→R := fun u=>v (C u.succ)
  have tE u e : dot (tail u) (E e)=0 := by
    refine Fin.cases (motive:=fun e=>dot (tail u) (E e)=0) ?_ ?_ e
    · change dot (v (B.A k u.succ)) (P.cov j).pk.val=0
      have geo := simplex_family_compact_pair_geometry (fun u=>B.k u+1) P.W P.W0 P.WL Z P.o good
          B.A B.am B.dis B.F B.fm B.fi B.fa s K P.H P.Q P.S P.G P.frame ω v B.az B.l B.lp B.lz
          (fun _ : Fin 1=>⟨k,u.succ⟩) id (fun t=>Nat.lt_succ_self t) (fun i=>(P.cov i).pk) y yl P.iw P.iv
      simpa only [Fin.addCases_left] using geo.2.1 0 (Fin.castAdd f j)
    · intro e
      refine Fin.addCases (motive:=fun e=>dot (tail u) (E e.succ)=0) ?_ ?_ e
      · intro a
        simpa only [tail,C,E,TenthLowFamilyLabelsSixResidual.opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_left] using B.ao k i ki u.succ a.succ
      · intro a
        simpa only [tail,C,E,TenthLowFamilyLabelsSixResidual.opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_right] using B.ao k j kj u.succ a.succ
  have geom := physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o good s K P.H P.Q P.S P.G P.frame
  have tW e u : dot (P.W0 e) (tail u)=0 := geom.2.1 _ (B.am k u.succ) _ _
    (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>compact_weight_profile_mass _ _) (P.iv _ (B.am k u.succ)) e
  have Ew a b : dot (P.W0 a) (E b)=0 := H.pW a b
  have DW a : dot (P.W0 a) D=0 := geom.2.1 _ (B.dm d) _ _
    (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>compact_weight_profile_mass _ _) (P.iv _ (B.dm d)) a
  have ED a : dot (E a) D=0 := Fin.cases (motive:=fun a=>dot (E a) D=0) qd
    (fun a=>Fin.addCases (motive:=fun a=>dot (E a.succ) D=0)
      (fun a=>by simpa only [E,TenthLowFamilyLabelsSixResidual.opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_left] using B.ed i a.succ d)
      (fun a=>by simpa only [E,TenthLowFamilyLabelsSixResidual.opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_right] using B.ed j a.succ d) a) a
  have TD a : dot (tail a) D=0 := B.ed k a.succ d
  let ref := joinVectors tail (fun _ : Fin 1=>D)
  have ri : CoordinateIndependent ref := AwgnFieldProjection.independent_orthogonal_join _ _
    (B.tail_independent k) (one_row_independent_of_positive _ dp) (fun a _=>TD a)
  have Wr a b : dot (P.W0 a) (ref b)=0 := Fin.addCases (motive:=fun b=>dot (P.W0 a) (ref b)=0)
    (fun b=>by simpa only [ref,joinVectors,Fin.addCases_left,dot_comm (P.W0 a)] using tW a b)
    (fun _=>by simpa only [ref,joinVectors,Fin.addCases_right] using DW a) b
  have Er a b : dot (E a) (ref b)=0 := Fin.addCases (motive:=fun b=>dot (E a) (ref b)=0)
    (fun b=>by simpa only [ref,joinVectors,Fin.addCases_left,dot_comm (E a)] using tE b a)
    (fun _=>by simpa only [ref,joinVectors,Fin.addCases_right] using ED a) b
  let E' := joinVectors E (fun _ : Fin 1=>D)
  have EI : CoordinateIndependent E' := AwgnFieldProjection.independent_orthogonal_join _ _ H.pInd
    (one_row_independent_of_positive _ dp) (fun a _=>ED a)
  have E'W a b : dot (P.W0 a) (E' b)=0 := Fin.addCases (motive:=fun b=>dot (P.W0 a) (E' b)=0)
    (fun b=>by simpa only [E',joinVectors,Fin.addCases_left] using Ew a b)
    (fun _=>by simpa only [E',joinVectors,Fin.addCases_right] using DW a) b
  have span x (xw : ∀ a,dot (P.W0 a) x=0) (xe : ∀ a,dot (E' a) x=0)
      (xc : ∀ (_ : Fin 1) a,dot (v (C a)) x=0) : x=(fun _=>0) := by
    apply any_orthogonal_three_family_full_span_six (by omega) P.W0 E ref geom.1 H.pInd ri Ew Wr Er x xw
    · intro a
      simpa only [E',joinVectors,Fin.addCases_left] using xe (Fin.castAdd 1 a)
    · exact fun a=>Fin.addCases (motive:=fun a=>dot (ref a) x=0)
        (fun a=>by simpa only [ref,joinVectors,Fin.addCases_left] using xc 0 a.succ)
        (fun _=>by simpa only [ref,joinVectors,Fin.addCases_right,E',Fin.addCases_left] using xe (Fin.natAdd ((B.k i+B.k j)+1) (0:Fin 1))) a
  let Wρ := fun t=>P.W (ρ t)
  let Zρ := fun t=>Z (ρ t)
  let sρ := fun t=>s (ρ t)
  let fr := physical_mixed_frame_along_strict_steps Z P.W P.o good s K P.H P.Q P.S P.G ρ rs P.frame
  let D0 : Fin 1→CentroidBlock m := fun _=>B.D d
  let M : Fin (((B.k i+1)+(B.k j+1))+1)→CentroidBlock m := Fin.addCases A D0
  have ds a : B.D d≠A a := by
    refine Fin.addCases (motive:=fun a=>B.D d≠A a) ?_ ?_ a
    · intro a;simpa only [A,TenthLowFamilyLabelsSixResidual.opposedSites,Fin.addCases_left] using B.da d i a
    · intro a;simpa only [A,TenthLowFamilyLabelsSixResidual.opposedSites,Fin.addCases_right] using B.da d j a
  have MI : Function.Injective M :=
    fin_join_injective_disjoint A D0 H.inj (fun _ _ _=>Subsingleton.elim _ _) (fun a b=>Ne.symm (ds a))
  have mg a : good (M a) := Fin.addCases (motive:=fun a=>good (M a))
    (fun a=>by simpa only [M,Fin.addCases_left] using H.mem a)
    (fun _=>by simpa only [M,Fin.addCases_right] using B.dm d) a
  have ca u a : C u≠A a := by
    refine Fin.addCases (motive:=fun a=>C u≠A a) ?_ ?_ a
    · intro a;simpa only [A,TenthLowFamilyLabelsSixResidual.opposedSites,Fin.addCases_left] using B.dis k i ki u a
    · intro a;simpa only [A,TenthLowFamilyLabelsSixResidual.opposedSites,Fin.addCases_right] using B.dis k j kj u a
  have ma a (pa : ∀ j,a≠A j) (pd : a≠B.D d) (u : Fin (((B.k i+1)+(B.k j+1))+1)) : a≠M u :=
    Fin.addCases (motive:=fun u=>a≠M u)
      (fun u=>by simpa only [M,Fin.addCases_left] using pa u)
      (fun _=>by simpa only [M,Fin.addCases_right] using pd) u
  let q := fun t=>compactSiteWeight (fun _ : Fin 1=>Q t) 0
  let g := fun t=>H.g (R0.σ t)
  let α := fun t=>H.α (R0.σ t)
  let cal := fun t=>H.Cal (R0.σ t)
  let inv := fun t=>compactSiteWeight (fun _ : Fin 1=>Zρ t (B.D d)) 0
  have qL : RealConverges q 0 := wz ▸ R0.wL
  have dL : RealConverges inv 0 := B.dz d ▸ Lρ _ _ (P.iw _ (B.dm d))
  have t0 : ∃ a,R0.x a≠0 := by
    apply Classical.byContradiction
    intro no
    have D0 : D=(fun _=>0) := by
      funext a
      have J := congrFun opp a
      have zx : R0.x a=0 := Classical.byContradiction (fun e=>no ⟨a,e⟩)
      have eq : D a=0 := by
        rw [zx] at J
        have C:=AwgnFieldToolkit.div_mul_cancel (a:=(1:R)) (show c≠0 by grind only)
        have H := congrArg (fun x:R=>x*(1/c)) J
        grind only
      exact eq
    have Z := dp
    change 0<dot D D at Z
    rw [D0,AwgnFieldProjection.dot_zero_right] at Z
    grind only
  obtain ⟨u,xu⟩ := t0
  let Lσ := fun (U : Nat→R) (a : R) (H : RealConverges U a)=>limit_along_strict_steps U a H R0.σ R0.ss
  have gap := vanishing_to_nonzero_scale_ratio
    (fun t=>orthogonalResidual (Wρ t) (fr.2.2.2.2.2.2.2.1 t) (U t) u)
    g q (R0.x u) xu (fun _=>compact_weight_positive _ _) (Lσ _ _ (H.van u)) (R0.xG u)
  have room a b : ∃ C:R,0≤C ∧ ∃ N,∀ t,N≤t→realAbs (cal t a b/(g t*α t b))≤C := by
    obtain ⟨C,C0,N,Q⟩ := H.cRoom a b
    exact ⟨C,C0,N,fun t ht=>Q _ (Nat.le_trans ht (AwgnBisection.strict_steps_ge_id _ R0.ss t))⟩
  have qcross := R0.head.external_relative (B.D d) (B.dm d) ds
  have deficit := nested_fine_macro_deficit_limit U (fun t=>Zρ t (B.D d)) Q (fun t=>Zρ t (B.D d))
    q inv K R0.x D (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>le_of_lt (compact_weight_positive _ _))
    qL dL R0.xL (fun a=>Lρ _ _ (P.iv _ (B.dm d) a)) qcross
  have anti : R0.x=(fun a=> -(coordinates (fun _ : Fin 1=>D) (fun _=>c) a)) := by
    rw [opp]
    funext a
    simp only [coordinates,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero,D]
  obtain ⟨J,θ,θp,θm,θrate,probe⟩ := multistage_regular_exact_retune_from_actual_rates Wρ P.W0 geom.1
    (fun a b=>Lρ _ _ (P.WL a b)) E (fun _=>D) EI E'W Zρ P.o good A D0 mg MI sρ q g K P.H P.Q P.S P.G
    fr (fun t=>sp (ρ t)) (fun t=>H.gp (R0.σ t)) (fun _=>compact_weight_positive _ _) gap α cal
    (fun t=>H.pos (R0.σ t)) (fun t=>H.mass (R0.σ t)) room R0.x (fun _=>c) (fun _=> -(dot R0.x D))
    (fun _=>cp) anti (fun a b=>Lσ _ _ (H.cL a b)) (fun _ a=>Lρ _ _ (P.iv _ (B.dm d) a)) (fun _=>dL)
    R0.xG (fun _=>deficit) (fun a=>Lσ _ _ (H.room a)) (fun a b=>Lσ _ _ (H.rate a b))
  let η := fun t=>ρ (t+J)
  have eS : StrictSteps η := strict_steps_compose_sequences ρ (fun t=>t+J) rs (fun t=>Nat.add_lt_add_right (Nat.lt_succ_self t) J)
  let Lη := fun (U : Nat→R) (a : R) (H : RealConverges U a)=>limit_along_strict_steps U a H η eS
  let shift := fun (U : Nat→R) (a : R) (H : RealConverges U a)=>convergence_after_common_tail U a H J
  let frη := physical_mixed_frame_along_strict_steps Z P.W P.o good s K P.H P.Q P.S P.G η eS P.frame
  let pk := (P.cov k).pk.rebase η eS
  obtain ⟨δ,ds,edges⟩ := simplex_family_with_zero_merge_target_edges_fiveSixResidual (fun _ : Fin 1=>B.k k)
    (fun t=>P.W (η t)) P.W0 (fun a b=>Lη _ _ (P.WL a b)) (fun t=>Z (η t)) P.o good (fun t=>s (η t)) K P.H P.Q P.S P.G
    (fun t=>sp (η t)) frη M mg MI θ θp θm θrate E' (fun _=>C) (fun _=>B.am k)
    (fun _ a=>ma _ (ca a) (Ne.symm (B.da d k a))) (fun i j h=>(h (Subsingleton.elim _ _)).elim)
    v ω (fun _=>B.az k) (fun _=>B.l k) (fun _=>B.lp k) (fun _=>B.lz k) span (fun _=>pk)
    (fun _ a=>shift _ _ (zero a)) B.F B.fm (fun a=>ma _ (H.fdis a) (Ne.symm (B.df d a)))
    (fun a _=>B.fa a k) (fun a b=>shift _ _ (finite a b)) probe
    (fun D h=>Lη _ _ (P.iw D h)) (fun D h j=>Lη _ _ (P.iv D h j))
  let ψ := fun t=>η (δ t)
  have ps := strict_steps_compose_sequences η δ eS ds
  exact stable_group_witness_from_head (fun _ : Fin 1=>B.k k) good Z B.F M (fun _=>C) mg (fun _=>B.am k)
    (fun a _ b=>Ne.symm (ma _ (ca b) (Ne.symm (B.da d k b)) a)) (fun a b ne=>(ne (Subsingleton.elim _ _)).elim)
    (fun a u=>Ne.symm (ma _ (H.fdis u) (Ne.symm (B.df d u)) a)) (fun _ a u=>Ne.symm (B.fa u k a))
    ψ ps (fun t=>θ (δ t)) (fun t _=>(P.cov k).pk.α (ψ t))
    (fun t j=>le_of_lt (θp _ _)) (fun _=>θm _) (fun t _ j=>le_of_lt ((P.cov k).pk.ap _ _))
    (fun t _=>(P.cov k).pk.am _) edges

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
