import AWGNFourteenthHeightEightOneActivatedOnlyTriangle
import AWGNHistoricalCenteredGuardFamilyFullTerminalSeven
import AWGNHistoricalCenteredGuardFamilyWithSpareTerminalSeven
import AWGNIndependentCenterProbeWithGuards
import AWGNPreparedGuardSponsorRay

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum joinVectors CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 22000000 in
theorem LowSomeGuardsInitialActivationSevenResidual.height_eight_secondary_mixed_triangle_finish
    {m n f h c : Nat} {base : List (CentroidBlock m)} {ω : CentroidBlock m→R}
    {v : CentroidBlock m→Fin (n+7)→R} {B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h}
    {i j : Fin B.q} {d : Fin 1→Fin B.b} {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    {P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l} {y : Fin f→Fin (n+7)→R}
    (H : LowSomeGuardsInitialActivationSevenResidual B i j d P y) (l : Fin c→Fin B.b) (li : Function.Injective l)
    (dl : ∀ k u,d k≠l u) (cross : ∀ k u,dot (v (B.D (d k))) (v (B.D (l u)))=0)
    (rank : B.k i+B.k j=3)
    (σ : Nat→Nat) (ss : StrictSteps σ) (O : HistoricalCompactOn H.stage P.W0 ω v σ)
    (oz : O.weight=0) (kz : (P.cov j).pk.weight=0)
    (r : R) (rp : 0<r) (g : Fin c→R) (gp : ∀ k,0<g k)
    (balance : ∀ u,O.val u+r*(P.cov j).pk.val u+coordinates (fun k=>v (B.D (l k))) g u=0)
    (CI : CoordinateIndependent (Fin.cases (P.cov j).pk.val (fun k=>v (B.D (l k)))))
    (qy : ∀ u,dot (P.cov j).pk.val (y u)=0) (dy : ∀ k u,dot (v (B.D (l k))) (y u)=0)
    (spare : c=2 ∨ (c=1 ∧ ∃ k : Fin B.b,
      (∀ u,d u≠k) ∧ (∀ u,l u≠k) ∧
      (∀ u,dot (v (B.D (d u))) (v (B.D k))=0) ∧ (∀ u,dot (v (B.D (l u))) (v (B.D k))=0) ∧
      dot (P.cov j).pk.val (v (B.D k))=0))
    (K0 : 0≤K) (sp : ∀ t,0<s t) (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j)) :
    OneMacroTerminalSevenResidual base Z B.F (f+1) := by
  let A := B.activatesSomeSites i d
  let C := B.A j
  let E := B.activatesSomeProbes i d
  let F : Fin (B.k j)→Fin (n+7)→R := fun a=>v (C a.succ)
  let D := fun a=>B.D (l a)
  let G := fun a=>v (D a)
  let q := (P.cov j).pk.val
  let EF := joinVectors E F
  let Head := joinVectors (Fin.cases q EF) G
  have ei : CoordinateIndependent EF :=
    AwgnFieldProjection.independent_orthogonal_join _ _ H.pInd (B.tail_independent j) (fun a b=>H.pTail a b.succ)
  have qF a : dot (F a) q=0 := (P.cov j).pk.Aval a.succ
  have EFq a : dot (EF a) q=0 := Fin.addCases (motive:=fun a=>dot (EF a) q=0)
    (fun a=>by simpa only [EF,joinVectors,Fin.addCases_left] using H.pJ a)
    (fun a=>by simpa only [EF,joinVectors,Fin.addCases_right] using qF a) a
  have GD a k : dot (EF a) (G k)=0 := Fin.addCases (motive:=fun a=>dot (EF a) (G k)=0)
    (fun a=>by simpa only [EF,joinVectors,Fin.addCases_left] using H.pD (l k) (fun u=>dl u k) a (fun u=>cross u k))
    (fun a=>by simpa only [EF,joinVectors,Fin.addCases_right] using B.ed j a.succ (l k)) a
  have hi : CoordinateIndependent Head := independent_center_probe_with_guards q EF G CI ei EFq GD
  have joinOr (x : Fin (n+7)→R) (qx : dot q x=0) (Ex : ∀ a,dot (E a) x=0)
      (Fx : ∀ a,dot (F a) x=0) (Gx : ∀ a,dot (G a) x=0) (a : Fin (((B.k i+1)+(B.k j))+1+c)) : dot (Head a) x=0 := by
    refine Fin.addCases (motive:=fun a=>dot (Head a) x=0) ?_ ?_ a
    · intro a
      simp only [Head,joinVectors,Fin.addCases_left]
      exact Fin.cases (motive:=fun a=>dot (Fin.cases q EF a) x=0) qx
        (fun a=>Fin.addCases (motive:=fun a=>dot (EF a) x=0)
          (fun a=>by simpa only [EF,joinVectors,Fin.addCases_left] using Ex a)
          (fun a=>by simpa only [EF,joinVectors,Fin.addCases_right] using Fx a) a) a
    · intro a;simpa only [Head,joinVectors,Fin.addCases_right] using Gx a
  have geo := physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame
  have proj (D : CentroidBlock m) (dm : D∈base) (u : Fin n) : dot (P.W0 u) (v D)=0 :=
    geo.2.1 _ dm _ _ (fun _=>le_of_lt (compact_weight_positive _ _))
      (fun _=>compact_weight_profile_mass _ _) (P.iv _ dm) u
  have hW u a : dot (P.W0 u) (Head a)=0 := (dot_comm _ _).trans
    (joinOr _ ((dot_comm _ _).trans ((P.cov j).pk.Wval u)) (fun a=>(dot_comm _ _).trans (H.pW u a))
      (fun a=>(dot_comm _ _).trans (proj _ (B.am j a.succ) u))
      (fun a=>(dot_comm _ _).trans (proj _ (B.dm (l a)) u)) a)
  let cap := P.frame.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have fy u a : dot (F a) (y u)=0 := positive_dependency_polar_is_orthogonal (fun a=>v (C a)) (B.l j) (B.lp j) (B.lz j) (y u)
    (fun a=>projected_polar_from_diverging_anchor (fun t=>Z t (C a)) (fun t=>Z t (B.F u))
      (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t (C a)) 0) _ _ K
      (fun _=>le_of_lt (compact_weight_positive _ _)) (B.az j a ▸ P.iw _ (B.am j a))
      (P.iv _ (B.am j a)) (yl u)
      (fun t=>cap _ _ _ (B.am j a) (B.fm u) (Ne.symm (B.fa u j a)))) a.succ
  have hy a u : dot (Head a) (y u)=0 := joinOr _ (qy u) (fun a=>H.pY a u) (fy u) (fun a=>dy a u) a
  have opp : O.val=(fun u=> -(r*q u+coordinates G g u)) := funext (fun u=>by have h:=balance u;change O.val u+r*q u+coordinates G g u=0 at h;grind only)
  have an : ∃ u,O.val u≠0 := by
    apply Classical.byContradiction
    intro no
    have z : O.val=(fun _=>0) := funext (fun u=>Classical.byContradiction (fun h=>no ⟨u,h⟩))
    have h := O.mass
    rw [oz,z] at h
    simp [coordSize,realAbs,AwgnFieldProjection.finSum_zero] at h
    grind only
  obtain ⟨rates⟩ := (P.cov j).centered P.WL P.frame (B.am j) kz (B.lp j) (B.lm j) (B.lz j) (fun a=>P.iv _ (B.am j a))
  have da a := H.ddis (l a) (fun u=>dl u a)
  have di : Function.Injective D := fun _ _ eq=>li (B.di eq)
  rcases spare with full|⟨one,k,dk,lk,dkO,lkO,qk⟩
  · exact historical_centered_head_guard_family_full_terminal_seven_height_eight H.stage σ ss O (P.cov j).pk rates
      (fun a=>a.succ) (fun _=>rfl) H.mem (B.am j) H.inj (B.ai j) (fun a b=>Ne.symm (H.jdis b a))
      D (fun a=>B.dm (l a)) (fun a=>B.dz (l a)) da (fun a=>B.da (l a) j) di 0 0 K0 sp P.WL P.iw P.iv r g rp gp oz kz opp an
      hi hW (by omega) B.F B.fm H.fdis (fun a=>B.fa a j) (fun a k=>Ne.symm (B.df (l k) a)) y yl hy
  · let S₀ := B.D k
    have SI : CoordinateIndependent (fun _ : Fin 1=>v S₀) :=
      independent_injective_owner_subframe _ B.dd (fun _ : Fin 1=>k) (fun _ _ _=>Subsingleton.elim _ _)
    have hS a : dot (Head a) (v S₀)=0 :=
      joinOr _ qk (fun a=>H.pD k dk a dkO) (fun a=>B.ed j a.succ k) lkO a
    exact historical_centered_head_guard_family_with_spare_terminal_seven_height_eight H.stage σ ss O (P.cov j).pk rates
      (fun a=>a.succ) (fun _=>rfl) H.mem (B.am j) H.inj (B.ai j) (fun a b=>Ne.symm (H.jdis b a))
      D (fun a=>B.dm (l a)) (fun a=>B.dz (l a)) da (fun a=>B.da (l a) j) di 0 0 K0 sp P.WL P.iw P.iv r g rp gp oz kz opp an hi hW
      S₀ (B.dm k) (B.dz k) (H.ddis k dk) (B.da k j) (fun a e=>lk a (B.di e.symm)) SI hS (by omega)
      B.F B.fm H.fdis (fun a=>B.fa a j) (fun a k=>Ne.symm (B.df (l k) a)) (B.df k) y yl hy

set_option maxHeartbeats 17000000 in
theorem LowSomeGuardsInitialActivationSevenResidual.height_eight_triangle_pending_finish
    {m n f h : Nat} {base : List (CentroidBlock m)} {ω : CentroidBlock m→R}
    {v : CentroidBlock m→Fin (n+7)→R} {B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h}
    {i j : Fin B.q} {d : Fin 1→Fin B.b} {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    {P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l} {y : Fin f→Fin (n+7)→R}
    (H : LowSomeGuardsInitialActivationSevenResidual B i j d P y) (l : Fin 2→Fin B.b) (li : Function.Injective l)
    (dl : ∀ k u,d k≠l u) (cross : ∀ k u,dot (v (B.D (d k))) (v (B.D (l u)))=0)
    (rank : B.k i+B.k j=3)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (pending : H.HeightEightSingleActivationTrianglePending l) :
    OneMacroTerminalSevenResidual base Z B.F (f+1) := by
  rcases pending with ⟨σ,ss,O,tri,oz,kz,r,g,rp,gp,eq,ind,qy,dy⟩|⟨k,k',neq,σ,ss,O,tri,oz,kz,r,g,rp,gp,eq,ind,qD,qy,dy,oD⟩
  · exact H.height_eight_secondary_mixed_triangle_finish l li dl cross rank σ ss O oz kz r rp g gp eq ind qy dy
      (Or.inl rfl) K0 sp yl
  · let l' : Fin 1→Fin B.b := fun _=>l k
    let g' : Fin 1→R := fun _=>g
    have eq' u : O.val u+r*(P.cov j).pk.val u+coordinates (fun a=>v (B.D (l' a))) g' u=0 := by
      simpa only [coordinates,l',g',AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero] using eq u
    exact H.height_eight_secondary_mixed_triangle_finish l' (fun _ _ _=>Subsingleton.elim _ _)
      (fun a _=>dl a k) (fun a _=>cross a k) rank σ ss O oz kz r rp g' (fun _=>gp) eq' ind qy (fun _=>dy)
      (Or.inr ⟨rfl,l k',fun a=>dl a k',fun _ e=>neq (li e),fun a=>cross a k',fun _=>oD,qD⟩) K0 sp yl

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
