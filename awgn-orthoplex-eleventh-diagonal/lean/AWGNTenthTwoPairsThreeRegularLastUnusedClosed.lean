import AWGNTenthTwoPairsThreeRegularProperFirst
import AWGNSecondRetuneFromActualRates
import AWGNTenthTwoPairsThreeRegularFullSupport

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent joinVectors)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 21500000 in
theorem TwoPairsThreeRegularDivergentPacket.proper_last_unused_closed {m n f b : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+5)→R}
    {L : TwoPairsThreeRegularLabels base ω v} {F : Fin f→CentroidBlock m} {y : Fin f→Fin (n+5)→R}
    {Z : Nat→CentroidBlock m→Fin (n+5)→R} {s : Nat→R} {K : R}
    (P : TwoPairsThreeRegularDivergentPacket base ω v L F y Z s K)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (sL : RealConverges s 0)
    (mass : ∀ B∈base,ω B+coordSize (v B)=1)
    (fg : ∀ i,F i∈base) (fi : Function.Injective F)
    (fa : ∀ i j k,F i≠L.A j k) (df : ∀ i j,L.D i≠F j)
    (r : Fin 2) (wz : (P.pk r).weight=0) (other : 0<(P.pk (other_polar_label r)).weight)
    (pick : Fin b→Fin 3) (pi : Function.Injective pick)
    (sepPick : ∀ j,(∀ i,pick i≠j)→∀ i,dot (v (L.D j)) (v (L.D (pick i)))=0)
    (coef : Fin b→R) (act : ∀ a,0<coef a)
    (last : Fin 3) (absent : ∀ i,pick i≠last)
    (cover : ∀ j,j=last∨∃ i,pick i=j)
    (oldB : ∀ i,dot (v (L.D (pick i))) (P.pk (other_polar_label r)).val=0)
    (oldF : ∀ i j,dot (v (L.D (pick i))) (y j)=0)
    (aRep : (P.pk r).val=(fun j=> -(coordinates (fun a=>v (L.D (pick a))) coef j))) :
    let A := pairRegularSites (L.A r) (fun a=>L.D (pick a))
    let A' := appendReservedOwner A (L.D last)
    let o' := other_polar_label r
    ∃ σ,StrictSteps σ ∧ ∃ θ : Nat→Fin ((2+b)+1)→R,
      (∀ t i,0≤θ t i) ∧ (∀ t,finSum (θ t)=1) ∧
      HasTargetDotEdges (2+f) (fun t=>Fin.cases (coordinates (fun j=>Z (σ t) (A' j)) (θ t))
        (Fin.addCases (m:=1) (fun _=>coordinates (fun i=>Z (σ t) (L.A o' i)) ((P.pk o').α (σ t)))
          (fun i=>Z (σ t) (F i)))) := by
  intro A A' o'
  let good := fun D=>D∈base
  let V := fun i=>v (L.D i)
  let a := v (L.A r 0)
  let a' := fun j=>a j/dot a a
  let E : Fin (b+1)→Fin (n+5)→R := Fin.cases a' (fun i=>V (pick i))
  let D := L.D last
  let V₁ : Fin 1→Fin (n+5)→R := fun _=>V last
  let E' := AwgnFieldProjection.joinVectors E V₁
  have ne : o'≠r := other_polar_label_ne _
  obtain ⟨ψ,ps,α,ap,am,rates,phase⟩ := P.proper_first_routes K0 sp sL mass fg fi fa df r wz other pick pi sepPick coef act aRep
  rcases phase with done | ⟨Q,c,g,Cal,c0,act',old,_,newB,newF,gp,gap,sRoom,cRoom,cL,qz,xL,xGlob,rel⟩
  · let θ := fun t=>appendReservedOwner (α t) (0:R)
    have m t : finSum (θ t)=1 := by
      rw [show θ t=appendReservedOwner (α t) 0 from rfl,appended_reserved_owner_mass,am,AwgnFieldToolkit.add_zero]
    have p t i : 0≤θ t i := Fin.addCases (m:=2+b) (n:=1) (motive:=fun i=>0≤θ t i)
      (fun i=>by simpa only [θ,append_reserved_owner_left] using le_of_lt (ap t i))
      (fun _=>by simp only [θ,append_reserved_owner_right];exact AwgnFieldToolkit.le_refl) i
    have eq t : coordinates (fun j=>Z (ψ t) (A' j)) (θ t)=coordinates (fun j=>Z (ψ t) (A j)) (α t) := by
      funext j
      unfold coordinates
      rw [AwgnFieldProjection.finSum_partition (m:=2+b) (k:=1)]
      simp only [A',θ,append_reserved_owner_left,append_reserved_owner_right,AwgnFieldToolkit.zero_mul,
        AwgnFieldProjection.finSum_zero,AwgnFieldToolkit.add_zero]
    exact ⟨ψ,ps,θ,p,m,by simpa only [eq] using done⟩
  · have zero j (ne : j≠last) : c j=0 := by
      rcases cover j with h|⟨i,h⟩
      · exact False.elim (ne h)
      · rw [←h];exact old i
    have cp : 0<c last := by
      obtain ⟨j,jp⟩ := act'
      by_cases n : j=last
      · rwa [n] at jp
      · have z:=zero j n;grind only
    have xeq : coordinates V c=(fun j=>c last*V last j) := by
      funext j
      unfold coordinates
      rw [show (fun i=>c i*V i j)=(fun i=>if i=last then c i*V i j else 0) from funext (fun i=>by
        by_cases e : i=last
        · simp only [e,ite_true]
        · simp only [e,ite_false,zero i e,AwgnFieldToolkit.zero_mul]),AwgnFieldProjection.finSum_single]
    let Zψ := fun t=>Z (ψ t)
    let Wψ := fun t=>P.W (ψ t)
    let sψ := fun t=>s (ψ t)
    let fψ := physical_mixed_frame_along_strict_steps Z P.W P.o good s K P.H P.Q P.Sa P.Ga ψ ps P.frame
    let Lψ := fun (u : Nat→R) (c : R) (h : RealConverges u c)=>limit_along_strict_steps u c h ψ ps
    let κ := fun t=>compactSiteWeight (fun _ : Fin 1=>Q t) 0
    let G := fun t=>coordinates (fun j=>Zψ t (A j)) (α t)
    let inv := fun t=>compactSiteWeight (fun _ : Fin 1=>Zψ t D) 0
    let z := fun j=> -(c last*V last j)
    have geom := physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o good s K P.H P.Q P.Sa P.Ga P.frame
    have norm D (dg : good D) i : dot (P.W0 i) (v D)=0 :=
      geom.2.1 _ dg _ _ (fun _=>le_of_lt (compact_weight_positive _ _))
        (fun _=>compact_weight_profile_mass _ _) (P.iv _ dg) i
    have aP : 0<dot a a := by
      apply centroid_heavy_self_positive
      have Q:=mass _ (L.am r 0)
      rwa [L.az,AwgnFieldToolkit.zero_add] at Q
    have ae : a'=(fun j=>(1/dot a a)*a j) := by funext j;dsimp [a'];grind only
    have ap' : 0<dot a' a' := by
      have H := inverse_positive_of_positive _ aP
      rw [ae,dot_scale_left_real,dot_scale_right_real]
      exact AwgnFieldToolkit.mul_pos H (AwgnFieldToolkit.mul_pos H aP)
    have ed j : dot a' (V j)=0 := by rw [ae,dot_scale_left_real];change _*dot (v (L.A r 0)) (v (L.D j))=0;rw [L.eo,AwgnFieldToolkit.mul_zero]
    have EI : CoordinateIndependent E := independent_orthogonal_cons a' _ ap'
      (independent_injective_owner_subframe _ L.dd pick (fun _ _ h=>pi h)) (fun i=>ed (pick i))
    have Ex i : dot (E i) (V last)=0 := Fin.cases (motive:=fun i=>dot (E i) (V last)=0) (ed last)
      (fun j=>(dot_comm _ _).trans (sepPick last absent j)) i
    have EX : CoordinateIndependent E' := AwgnFieldProjection.independent_orthogonal_join _ _ EI
      (one_row_independent_of_positive _ (L.dp last)) (fun i _=>Ex i)
    have EW i j : dot (P.W0 i) (E' j)=0 :=
      Fin.addCases (motive:=fun j=>dot (P.W0 i) (E' j)=0)
        (fun j=>by
          simp only [E',AwgnFieldProjection.joinVectors,Fin.addCases_left]
          refine Fin.cases (motive:=fun j=>dot (P.W0 i) (E j)=0) ?_ (fun k=>norm _ (L.dm (pick k)) i) j
          change dot (P.W0 i) a'=0
          rw [ae,dot_scale_right_real,show dot (P.W0 i) a=0 from norm _ (L.am r 0) i,AwgnFieldToolkit.mul_zero])
        (fun j=>by simpa only [E',AwgnFieldProjection.joinVectors,Fin.addCases_right,V₁,V] using norm _ (L.dm last) i) j
    have ag i : good (A i) := Fin.addCases (m:=2) (n:=b) (motive:=fun i=>good (A i))
      (fun i=>by simpa only [A,pairRegularSites,Fin.addCases_left] using L.am r i)
      (fun j=>by simpa only [A,pairRegularSites,Fin.addCases_right] using L.dm (pick j)) i
    have ai : Function.Injective A := fin_join_injective_disjoint _ _ (L.ai r)
      (fun _ _ h=>pi (L.di h)) (fun i j=>Ne.symm (L.ad (pick j) r i))
    have disA Y (p : ∀ i,Y≠L.A r i) (q : ∀ i,Y≠L.D (pick i)) i : Y≠A i :=
      Fin.addCases (m:=2) (n:=b) (motive:=fun i=>Y≠A i)
        (fun i=>by simpa only [A,pairRegularSites,Fin.addCases_left] using p i)
        (fun i=>by simpa only [A,pairRegularSites,Fin.addCases_right] using q i) i
    have ag' i : good (A' i) := Fin.addCases (m:=2+b) (n:=1) (motive:=fun i=>good (A' i))
      (fun i=>by simpa only [A',append_reserved_owner_left] using ag i)
      (fun _=>by simpa only [A',append_reserved_owner_right,D] using L.dm last) i
    have dd i : D≠A i := disA _ (L.ad last r) (fun j h=>absent j (L.di h.symm)) i
    have ai' : Function.Injective A' := append_reserved_owner_injective _ _ ai (fun j=>Ne.symm (dd j))
    have dis' Y (p : ∀ i,Y≠L.A r i) (q : ∀ i,Y≠L.D (pick i)) (d : Y≠D) i : Y≠A' i :=
      Fin.addCases (m:=2+b) (n:=1) (motive:=fun i=>Y≠A' i)
        (fun i=>by simpa only [A',append_reserved_owner_left] using disA _ p q i)
        (fun _=>by simpa only [A',append_reserved_owner_right] using d) i
    have dl : RealConverges inv 0 := by simpa only [inv,Zψ,D,L.dz] using Lψ _ _ (P.iw _ (L.dm last))
    have gL j' : RealConverges (fun t=>κ t*Q t j') (z j') := by
      have H:=xL j'
      change RealConverges (fun t=>κ t*Q t j') (-(coordinates V c j')) at H
      rwa [xeq] at H
    have deficit := nested_fine_macro_deficit_limit G (fun t=>Zψ t D) Q (fun t=>Zψ t D) κ inv K z (V last)
      (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>le_of_lt (compact_weight_positive _ _))
      qz dl gL (fun j=>Lψ _ _ (P.iv _ (L.dm last) j)) (rel last absent)
    have anti : z=(fun j=> -(coordinates V₁ (fun _=>c last) j)) := by
      funext j;unfold coordinates
      simp only [V₁,z,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero]
    obtain ⟨J,θ,θp,θm,rate,probe⟩ := multistage_regular_exact_retune_from_actual_rates Wψ P.W0 geom.1
      (fun i j=>Lψ _ _ (P.WL i j)) E V₁ EX EW Zψ P.o good A (fun _=>D) ag' ai' sψ κ g K P.H P.Q P.Sa P.Ga
      fψ (fun _=>sp _) gp (fun _=>compact_weight_positive _ _) gap α Cal ap am cRoom z
      (fun _=>c last) (fun _=> -(dot z (V last))) (fun _=>cp) anti cL
      (fun _ j=>Lψ _ _ (P.iv _ (L.dm last) j)) (fun _=>dl)
      (fun j=>by
        have H := xGlob j
        change RealConverges (fun t=>κ t*orthogonalResidual (Wψ t) (fψ.2.2.2.2.2.2.2.1 t) (G t) j)
          (-(coordinates V c j)) at H
        rwa [xeq] at H) (fun _=>deficit) sRoom rates
    let η := fun t=>t+J
    have es : StrictSteps η := fun t=>Nat.add_lt_add_right (Nat.lt_succ_self t) J
    let ρ := fun t=>ψ (η t)
    have rs := strict_steps_compose_sequences ψ η ps es
    let Lρ := fun (u : Nat→R) (c : R) (h : RealConverges u c)=>limit_along_strict_steps u c h ρ rs
    let fρ := physical_mixed_frame_along_strict_steps Z P.W P.o good s K P.H P.Q P.Sa P.Ga ρ rs P.frame
    let B : Fin 1→Fin 2→CentroidBlock m := fun _=>L.A o'
    let pc := fun (_ : Fin 1)=>(P.pk o').rebase ρ rs
    have span x (xw : ∀ i,dot (P.W0 i) x=0) (xe : ∀ i,dot (E' i) x=0)
        (xb : ∀ i j,dot (v (B i j)) x=0) : x=(fun _=>0) := by
      apply two_pair_three_polar_full_span P.W0 (fun i=>v (L.A i 0)) V geom.1 L.ee L.dd
        (fun i j=>norm _ (L.am j 0) i) (fun i j=>norm _ (L.dm j) i) L.eo x xw ?_ ?_
      · intro i
        rcases two_polar_label_covers r i with h|h
        · rw [h]
          have H := xe (Fin.castAdd 1 (0:Fin (b+1)))
          change dot a' x=0 at H
          rw [ae,dot_scale_left_real] at H
          have K := AwgnFieldToolkit.div_mul_cancel (a:=(1:R)) (show dot a a≠0 by grind only)
          have J := congrArg (fun x:R=>x*dot a a) H
          change dot a x=0
          grind only
        · rw [h];exact xb 0 0
      · intro i
        rcases cover i with h|⟨j,h⟩
        · rw [h]
          simpa only [E',AwgnFieldProjection.joinVectors,Fin.addCases_right,V₁] using xe (Fin.natAdd (b+1) (0:Fin 1))
        · rw [←h]
          simpa only [E',AwgnFieldProjection.joinVectors,Fin.addCases_left,E,Fin.cases_succ] using xe (Fin.castAdd 1 j.succ)
    have bzero : (P.pk o').val=(fun _=>0) :=
      vanishes_if_spanning_polar_orthogonal V (P.b (Fin.castAdd f o')) (P.pk o').val
        (by simpa only [Fin.addCases_left] using P.be (Fin.castAdd f o')) (fun i=>by
          rcases cover i with h|⟨j,h⟩
          · rw [h];exact newB _ cp
          · rw [←h];exact oldB j)
    have fzero j : y j=(fun _=>0) :=
      vanishes_if_spanning_polar_orthogonal V (P.b (Fin.natAdd 2 j)) (y j)
        (by simpa only [Fin.addCases_right] using P.be (Fin.natAdd 2 j)) (fun i=>by
          rcases cover i with h|⟨k,h⟩
          · rw [h];exact newF _ cp j
          · rw [←h];exact oldF k j)
    have pb0 (_ : Fin 1) j : RealConverges (fun t=>orthogonalResidual (fun i=>P.W (ρ t) ((P.pk o').p i))
        ((P.pk o').h (ρ t)) (coordinates (fun u=>Z (ρ t) (L.A o' u)) ((P.pk o').α (ρ t))) j) 0 := by
      have H := recovery_limit_when_weight_positive _ _ _ _ other ((P.pk o').weightL) ((P.pk o').valL j)
      have D : (P.pk o').val j/(P.pk o').weight=0 := by rw [bzero];grind only
      rw [D] at H
      exact Lρ _ _ H
    obtain ⟨δ,ds,out⟩ := antipodal_family_with_zero_merge_target_edges_five (fun t=>P.W (ρ t)) P.W0
      (fun i j=>Lρ _ _ (P.WL i j)) (fun t=>Z (ρ t)) P.o good (fun t=>s (ρ t)) K P.H P.Q P.Sa P.Ga
      (fun t=>sp _) fρ A' ag' ai' θ θp θm rate E' B (fun _=>L.am o')
      (fun _ j=>dis' _ (L.aa o' r ne j) (fun i=>Ne.symm (L.ad (pick i) o' j)) (Ne.symm (L.ad last o' j)))
      (fun i j h=>False.elim (h (Subsingleton.elim i j))) v ω (fun _=>L.az o') (fun _=>L.l o')
      (fun _=>L.lp o') (fun _=>L.lz o') span pc pb0 F fg
      (fun i=>dis' _ (fa i r) (fun j=>Ne.symm (df (pick j) i)) (Ne.symm (df last i))) (fun i _=>fa i o')
      (fun i j=>by simpa only [fzero] using Lρ _ _ (P.yf i j)) probe
      (fun D h=>Lρ _ _ (P.iw D h)) (fun D h j=>Lρ _ _ (P.iv D h j))
    have sz : (1+f)+1=2+f := by omega
    exact ⟨(fun t=>ρ (δ t)),strict_steps_compose_sequences ρ δ rs ds,(fun t=>θ (δ t)),
      (fun t i=>le_of_lt (θp _ i)),(fun t=>θm _),by simpa only [pc,PairCoveringCompactOnFive.rebase,sz] using out⟩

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
