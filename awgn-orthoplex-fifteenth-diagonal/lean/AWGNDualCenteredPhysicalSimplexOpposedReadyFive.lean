import AWGNSimplexFamilyMergedTargetEdgesFive
import AWGNPhysicalCenteredSimplexPacketFive
import AWGNDualSimplexConvexBalance

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 17000000 in
theorem dual_centered_physical_simplex_opposed_ready_five {m n a b : Nat}
    (W : Nat→Fin n→Fin (n+5)→R) (W0 : Fin n→Fin (n+5)→R)
    (_WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (Z : Nat→CentroidBlock m→Fin (n+5)→R) (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (s : Nat→R) (K H Q S G : R) (K0 : 0≤K) (sp : ∀ t,0<s t)
    (fr : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (A : Fin (a+1)→CentroidBlock m) (B : Fin (b+1)→CentroidBlock m)
    (ag : ∀ i,good (A i)) (bg : ∀ i,good (B i))
    (AB : Function.Injective (Fin.addCases (motive:=fun _=>CentroidBlock m) A B))
    (v : CentroidBlock m→Fin (n+5)→R)
    (pa : SimplexCompactCovering W W0 Z o good A s K S v id)
    (pb : SimplexCompactCovering W W0 Z o good B s K S v id)
    (RA : CenteredSimplexPhysicalRates W W0 Z o good A s K H Q S G fr v pa)
    (RB : CenteredSimplexPhysicalRates W W0 Z o good B s K H Q S G fr v pb)
    (r₀ : R) (r₀p : 0<r₀) (opp : ∀ j,pa.val j + r₀*pb.val j=0)
    (wa0 : pa.weight=0) (wb0 : pb.weight=0) :
    let E : Fin ((a+b)+1)→Fin (n+5)→R := Fin.cases pb.val
      (Fin.addCases (fun i : Fin a=>v (A i.succ)) (fun i : Fin b=>v (B i.succ)))
    CoordinateIndependent E →
    let _inv := fun t D=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0
    let sites := Fin.addCases (motive:=fun _=>CentroidBlock m) A B
    ∃ J : Nat,∃ θ : Nat→Fin ((a+1)+(b+1))→R,(∀ t i,0<θ t i) ∧ (∀ t,finSum (θ t)=1) ∧
      (∀ i j,RealConverges (fun t=>s (t+J)*s (t+J)*zeroSelfDeficit (fun l=>Z (t+J) (sites l)) K i j*θ t j/θ t i) 0) ∧
      (∀ t i,dot (E i) (orthogonalResidual (W (t+J)) (fr.2.2.2.2.2.2.2.1 (t+J))
        (coordinates (fun j=>Z (t+J) (sites j)) (θ t)))=0) := by
  intro E ind inv sites
  let U := fun t=>coordinates (fun i=>Z t (A i)) (pa.α t)
  let V := fun t=>coordinates (fun i=>Z t (B i)) (pb.α t)
  let P := fun t=>orthogonalResidual (fun i=>W t (pa.p i)) (pa.h t) (U t)
  let Pr := fun t=>orthogonalResidual (fun i=>W t (pb.p i)) (pb.h t) (V t)
  let w := RA.w
  let u := RB.w
  let hw := fr.2.2.2.2.2.2.2.1
  have wp := RA.wp
  have up := RB.wp
  let A₂ := fun t i=>orthogonalResidual (W t) (hw t) (Z t (A i))
  let B₂ := fun t i=>orthogonalResidual (W t) (hw t) (Z t (B i))
  obtain ⟨J,θ,γ,lam,mu,mix,ratio,mass,cmpA,cmpB,bal⟩ := dual_simplex_convex_balance A₂ B₂
    pa.α (fun t i=>inv t (A i)) pb.α (fun t i=>inv t (B i)) pa.ap pb.ap pa.am pb.am w u wp up
    (fun i=>v (A i)) (fun i=>v (B i)) pa.val pb.val r₀ r₀p opp ind
    RA.coarse RB.coarse RA.fine RB.fine RA.rawScaledL RB.rawScaledL RA.macroL RB.macroL
  let Aall : Fin ((a+1)+(b+1))→CentroidBlock m := fun i=>Fin.addCases (motive:=fun _=>CentroidBlock m) A B i
  let wt : Nat→Fin ((a+1)+(b+1))→R := fun t i=>Fin.addCases (motive:=fun _=>R) (θ t) (γ t) i
  let η := fun t=>t+J
  have es : StrictSteps η := fun t=>Nat.add_lt_add_right (Nat.lt_succ_self t) J
  let LL := fun (Y : Nat→R) (c : R) (h : RealConverges Y c)=>limit_along_strict_steps Y c h η es
  have ba i j : B i≠A j := by
    intro h
    have V := AB (show Aall (Fin.natAdd (a+1) i)=Aall (Fin.castAdd (b+1) j) by
      simpa only [Aall,Fin.addCases_right,Fin.addCases_left])
    have H := congrArg (fun i : Fin ((a+1)+(b+1))=>i.val) V
    change a+1+i.val=j.val at H
    have _ := j.isLt
    omega
  have rel := covering_simplex_relative_cross pa pb bg ba (fun t=>le_of_lt (sp t))
  have Adot : ∀ j,RealConverges (fun t=>w t*P t j) (pa.val j) := RA.ownMacroL
  have Bdot : ∀ j,RealConverges (fun t=>u t*Pr t j) (pb.val j) := RB.ownMacroL
  have deficit := nested_fine_macro_deficit_limit U V P Pr w u K pa.val pb.val
    (fun t=>le_of_lt (wp t)) (fun t=>le_of_lt (up t))
    (wa0 ▸ RA.wl) (wb0 ▸ RB.wl) Adot Bdot rel
  have ia : Function.Injective A := fun i j h=>Fin.ext
    (congrArg (fun i : Fin ((a+1)+(b+1))=>i.val) (AB
      (show Aall (Fin.castAdd (b+1) i)=Aall (Fin.castAdd (b+1) j) by simpa only [Aall,Fin.addCases_left])))
  have ib : Function.Injective B := by
    intro i j h
    have Hz := AB (show Aall (Fin.natAdd (a+1) i)=Aall (Fin.natAdd (a+1) j) by
      simpa only [Aall,Fin.addCases_right])
    have H := congrArg (fun i : Fin ((a+1)+(b+1))=>i.val) Hz
    change a+1+i.val=a+1+j.val at H
    exact Fin.ext (by omega)
  have cap := fr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have rate := balanced_pair_merge_entry_rates (fun t i=>Z (η t) (A i)) (fun t i=>Z (η t) (B i))
    (fun t=>pa.α (η t)) θ (fun t=>pb.α (η t)) γ (fun t=>s (η t)) (fun t=>w (η t)) (fun t=>u (η t)) lam mu
    (fun t=>pa.major (η t)) (fun t=>pb.major (η t)) K r₀ (-(dot pa.val pb.val)) K0 r₀p
    (fun t=>wp _) (fun t=>up _) (fun t=>(mix t).1) (fun t=>(mix t).2.1)
    (fun t=>pa.ap _) (fun t=>pb.ap _) (fun t i=>(cmpA t i).1) (fun t i=>(cmpB t i).1)
    (fun t=>pa.am _) (fun t=>pb.am _) (fun t i=>(cmpA t i).2) (fun t i=>(cmpB t i).2)
    (fun t=>pa.major0 _) (fun t=>pb.major0 _) (fun t=>pa.majorN _) (fun t=>pb.majorN _)
    (fun t i j ne=>cap _ _ _ (ag i) (ag j) (fun h=>ne (ia h)))
    (fun t i j ne=>cap _ _ _ (bg i) (bg j) (fun h=>ne (ib h)))
    (fun t i j=>cap _ _ _ (ag i) (bg j) (Ne.symm (ba j i)))
    (LL _ _ pa.majorL) (LL _ _ pb.majorL) (fun i=>LL _ _ (RA.scaleRoom i)) (fun i=>LL _ _ (RB.scaleRoom i)) ratio
    (LL _ _ deficit)
  have Ueq t : coordinates (fun i=>Z (η t) (Aall i)) (wt t)=
      (fun j=>coordinates (fun i=>Z (η t) (A i)) (θ t) j+coordinates (fun i=>Z (η t) (B i)) (γ t) j) := by
    funext j
    unfold coordinates
    rw [AwgnFieldProjection.finSum_partition (m:=a+1) (k:=b+1)]
    simp only [wt,Aall,Fin.addCases_left,Fin.addCases_right]
  have roweq t : (fun i=>Z (η t) (Aall i))=Fin.addCases (motive:=fun _=>Fin (n+5)→R)
      (fun i=>Z (η t) (A i)) (fun i=>Z (η t) (B i)) := by
    funext i
    refine Fin.addCases (motive:=fun i=>Z (η t) (Aall i)=Fin.addCases (motive:=fun _=>Fin (n+5)→R)
      (fun i=>Z (η t) (A i)) (fun i=>Z (η t) (B i)) i) ?_ ?_ i
    · intro i;simp only [Aall,Fin.addCases_left]
    · intro i;simp only [Aall,Fin.addCases_right]
  have Wp t i : 0<wt t i :=
    Fin.addCases (m:=a+1) (n:=b+1) (motive:=fun i=>0<wt t i) (fun a=>by simpa only [wt,Fin.addCases_left] using (cmpA t a).1)
      (fun b=>by simpa only [wt,Fin.addCases_right] using (cmpB t b).1) i
  have Wm t : finSum (wt t)=1 := by
    rw [AwgnFieldProjection.finSum_partition (m:=a+1) (k:=b+1)]
    simp only [wt,Fin.addCases_left,Fin.addCases_right,(mass t).1,(mass t).2,(mix t).2.2]
  have probe t i : dot (E i) (orthogonalResidual (W (η t)) (hw (η t))
      (coordinates (fun i=>Z (η t) (Aall i)) (wt t)))=0 := by
    rw [Ueq,orthogonal_residual_add_vectors,weighted_projection_residual_commute,weighted_projection_residual_commute]
    exact bal t i
  refine ⟨J,wt,Wp,Wm,?_,probe⟩
  intro i j
  change RealConverges (fun t=>s (η t)*s (η t)*zeroSelfDeficit (fun l=>Z (η t) (Aall l)) K i j*
    wt t j/wt t i) 0
  simpa only [roweq,wt] using rate i j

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
