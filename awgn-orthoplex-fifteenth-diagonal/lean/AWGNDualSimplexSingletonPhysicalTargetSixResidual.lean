import AWGNDualSimplexSingletonPhysicalReady
import AWGNThreeSimplexRankOneDoubleClosedFive
import AWGNSimplexFamilyMergedTargetEdgesFiveSixResidual

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 13000000 in
theorem dual_simplex_singleton_positive_span_targets_fiveSixResidual {m n a b f k : Nat}
    (bC : Fin k→Nat)
    (W : Nat→Fin n→Fin (n+6)→R) (W0 : Fin n→Fin (n+6)→R)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (Z : Nat→CentroidBlock m→Fin (n+6)→R) (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (s : Nat→R) (K H Q S G : R) (K0 : 0≤K) (sp : ∀ t,0<s t)
    (frame : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (A : Fin (a+1)→CentroidBlock m) (B : Fin (b+1)→CentroidBlock m) (D : CentroidBlock m)
    (C : (i : Fin k)→Fin (bC i+1)→CentroidBlock m)
    (ag : ∀ i,good (A i)) (bg : ∀ i,good (B i)) (dg : good D) (cg : ∀ i j,good (C i j))
    (ai : Function.Injective A) (bi : Function.Injective B)
    (ba : ∀ i j,B i≠A j) (da : ∀ i,D≠A i) (db : ∀ i,D≠B i)
    (ca : ∀ i j p,C i j≠A p) (cb : ∀ i j p,C i j≠B p) (cd : ∀ i j,C i j≠D)
    (cdis : ∀ i j,i≠j→∀ a b,C i a≠C j b)
    (v : CentroidBlock m→Fin (n+6)→R) (ω : CentroidBlock m→R) (dz : ω D=0)
    (pa : SimplexCompactCovering W W0 Z o good A s K S v id)
    (pb : SimplexCompactCovering W W0 Z o good B s K S v id)
    (pc : ∀ i,SimplexCompactCovering W W0 Z o good (C i) s K S v id)
    (RA : CenteredSimplexPhysicalRates W W0 Z o good A s K H Q S G frame v pa)
    (RB : CenteredSimplexPhysicalRates W W0 Z o good B s K H Q S G frame v pb)
    (az : pa.weight=0) (bz : pb.weight=0)
    (cz : ∀ i j,ω (C i j)=0)
    (cw : ∀ i,0<(pc i).weight) (cv : ∀ i j,(pc i).val j=0)
    (l : (i : Fin k)→Fin (bC i+1)→R) (lp : ∀ i j,0<l i j)
    (lz : ∀ i,coordinates (fun j=>v (C i j)) (l i)=(fun _=>0))
    (F : Fin f→CentroidBlock m) (fg : ∀ i,good (F i))
    (fa : ∀ i j,F i≠A j) (fb : ∀ i j,F i≠B j) (fd : ∀ i,F i≠D)
    (fc : ∀ i j m,F i≠C j m)
    (fL : ∀ i j,RealConverges (fun t=>Z t (F i) j) 0)
    (c e : R) (cp : 0<c) (ep : 0<e)
    (anti : ∀ j,pa.val j+c*pb.val j+e*v D j=0) :
    let E : Fin (((a+b)+1)+1)→Fin (n+6)→R := Fin.cases pb.val
      (Fin.cases (v D) (Fin.addCases (fun i : Fin a=>v (A i.succ)) (fun i : Fin b=>v (B i.succ))))
    CoordinateIndependent E →
    (∀ x : Fin (n+6)→R,(∀ i,dot (W0 i) x=0)→(∀ i,dot (E i) x=0)→
      (∀ i j,dot (v (C i j)) x=0)→x=(fun _=>0)) →
    let inv := fun t D=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0
    (∀ E,good E→RealConverges (fun t=>inv t E) (ω E)) →
    (∀ E,good E→∀ j,RealConverges (fun t=>inv t E*Z t E j) (v E j)) →
    let sites := entryJoin3 A B (fun _ : Fin 1=>D)
    ∃ σ,StrictSteps σ ∧ ∃ γ : Nat→Fin (((a+1)+(b+1))+1)→R,(∀ t i,0<γ t i) ∧ (∀ t,finSum (γ t)=1) ∧
      HasTargetDotEdges ((k+f)+1) (fun t=>Fin.cases
        (coordinates (fun i=>Z (σ t) (sites i)) (γ t))
        (Fin.addCases (fun k=>coordinates (fun i=>Z (σ t) (C k i)) ((pc k).α (σ t))) (fun i=>Z (σ t) (F i)))) := by
  intro E EI span inv wL vL sites
  have dz' : RealConverges (fun t=>inv t D) 0 := by simpa only [dz] using wL _ dg
  obtain ⟨J,γ,γp,γm,rate,probe⟩ := dual_simplex_singleton_physical_ready W W0 WL Z o good s K H Q S G K0 frame
    A B D ag bg dg ai bi ba da db v pa pb RA RB az bz c e cp ep anti EI dz' (vL _ dg)
  let η := fun t=>t+J
  have es : StrictSteps η := fun t=>Nat.add_lt_add_right (Nat.lt_succ_self t) J
  let L := fun (X : Nat→R) (u : R) (P : RealConverges X u)=>limit_along_strict_steps X u P η es
  let fr := physical_mixed_frame_along_strict_steps Z W o good s K H Q S G η es frame
  let pC := fun i=>(pc i).rebase η es
  let ab := Fin.addCases (motive:=fun _=>CentroidBlock m) A B
  have aba : Function.Injective ab :=
    fin_join_injective_disjoint A B ai bi (fun i j=>Ne.symm (ba j i))
  have dprev i : ab i≠D := Fin.addCases (m:=a+1) (n:=b+1) (motive:=fun i=>ab i≠D)
    (fun a=>by simpa only [ab,Fin.addCases_left] using Ne.symm (da a))
    (fun b=>by simpa only [ab,Fin.addCases_right] using Ne.symm (db b)) i
  have si : Function.Injective sites := append_reserved_owner_injective ab D aba dprev
  have abg i : good (ab i) := Fin.addCases (m:=a+1) (n:=b+1) (motive:=fun i=>good (ab i))
    (fun a=>by simpa only [ab,Fin.addCases_left] using ag a)
    (fun b=>by simpa only [ab,Fin.addCases_right] using bg b) i
  have sg i : good (sites i) :=
    Fin.addCases (m:=((a+1)+(b+1))) (n:=1) (motive:=fun i=>good (sites i))
      (fun j=>by simpa only [sites,entryJoin3,Fin.addCases_left] using abg j)
      (fun _=>by simpa only [sites,entryJoin3,Fin.addCases_right] using dg) i
  have nd X (xa : ∀ j,X≠A j) (xb : ∀ j,X≠B j) (xd : X≠D) i : X≠sites i := by
    refine Fin.addCases (m:=((a+1)+(b+1))) (n:=1) (motive:=fun i=>X≠sites i) ?_ ?_ i
    · intro j
      refine Fin.addCases (m:=a+1) (n:=b+1) (motive:=fun j=>X≠sites (Fin.castAdd 1 j)) ?_ ?_ j
      · intro j;simpa only [sites,entryJoin3_left] using xa j
      · intro j;simpa only [sites,entryJoin3_middle] using xb j
    · intro j;simpa only [sites,entryJoin3_right] using xd
  have Czero i j : RealConverges (fun t=>orthogonalResidual (fun u=>W t ((pc i).p u)) ((pc i).h t)
        (coordinates (fun j=>Z t (C i j)) ((pc i).α t)) j) 0 := by
    have H := recovery_limit_when_weight_positive _ _ _ _ (cw i) (pc i).weightL ((pc i).valL j)
    simpa only [id,cv,show (0:R)/(pc i).weight=0 by grind only] using H
  obtain ⟨δ,ds,edges⟩ := simplex_family_with_zero_merge_target_edges_fiveSixResidual bC (fun t=>W (η t)) W0
    (fun i j=>L _ _ (WL i j)) (fun t=>Z (η t)) o good (fun t=>s (η t)) K H Q S G (fun t=>sp _) fr sites sg si γ γp γm
    rate E C cg (fun i j=>nd _ (ca i j) (cb i j) (cd i j)) cdis v ω cz l lp lz span pC
    (fun i j=>L _ _ (Czero i j)) F fg (fun i=>nd _ (fa i) (fb i) (fd i)) fc
    (fun i j=>L _ _ (fL i j)) probe (fun D h=>L _ _ (wL D h)) (fun D h j=>L _ _ (vL D h j))
  exact ⟨(fun t=>η (δ t)),strict_steps_compose_sequences η δ es ds,(fun t=>γ (δ t)),
    (fun t=>γp _),(fun t=>γm _),edges⟩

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
