import AWGNFourteenthFivePairSelectors
import AWGNTenthActualFourPairsSingletonEnergy
import AWGNPairSingletonFirstMergeSevenResidual
import AWGNAntipodalFamilyCompactProbedMergeSevenResidual
import AWGNPostMergeOneLineTerminalSevenResidual
import AWGNEighthActualThreePairsSingletonEnergy

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent joinVectors)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 12000000 in
theorem five_pairs_one_regular_opposed_single_closed_sevenResidual {m n f : Nat}
    (W : Nat→Fin n→Fin (n+7)→R) (W0 : Fin n→Fin (n+7)→R)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (Z : Nat→CentroidBlock m→Fin (n+7)→R) (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (s : Nat→R) (K H Q S G : R) (K0 : 0≤K) (sp : ∀ t,0<s t)
    (frame : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (A : Fin 5→Fin 2→CentroidBlock m) (D : CentroidBlock m)
    (ag : ∀ i j,good (A i j)) (ai : ∀ i,Function.Injective (A i))
    (dg : good D) (da : ∀ i j,D≠A i j)
    (dis : ∀ i j,i≠j→∀ a b,A i a≠A j b)
    (v : CentroidBlock m→Fin (n+7)→R) (ω : CentroidBlock m→R)
    (az : ∀ i j,ω (A i j)=0) (dz : ω D=0)
    (pk : ∀ i,PairCoveringCompactOnUniversalResidual W W0 Z o good (A i) s K S v id)
    (cA : Fin 5→R) (cp : ∀ i,0<cA i) (opp : ∀ i j,v (A i 1) j= -(cA i*v (A i 0) j))
    (ep : ∀ i,0<dot (v (A i 0)) (v (A i 0))) (dp : 0<dot (v D) (v D))
    (ED0 : ∀ i,dot (v (A i 0)) (v D)=0)
    (E0 : Fin 5→Fin (n+7)→R) (Eeq : ∀ i,E0 i=v (A i 1))
    (EI : CoordinateIndependent E0) (ED : ∀ i,dot (E0 i) (v D)=0)
    (l : Fin 5→Fin 2→R) (lp : ∀ i j,0<l i j)
    (lz : ∀ i,coordinates (fun j=>v (A i j)) (l i)=(fun _=>0))
    (F : Fin f→CentroidBlock m) (fg : ∀ i,good (F i)) (fi : Function.Injective F)
    (fa : ∀ i j k,F i≠A j k) (df : ∀ i,D≠F i)
    (y : Fin f→Fin (n+7)→R) (yf : ∀ i j,RealConverges (fun t=>Z t (F i) j) (y i j))
    (r : Fin 5) (wz : (pk r).weight=0) (pos : ∀ i,i≠r→0<(pk i).weight)
    (c : R) (cpos : 0<c) (vo : ∀ j,(pk r).val j= -(c*v D j))
    (be : ∀ i,i≠r→∀ j,dot (E0 j) (pk i).val=0)
    (bd : ∀ i,i≠r→dot (v D) (pk i).val=0)
    (ye : ∀ i j,dot (E0 j) (y i)=0) (yd : ∀ i,dot (v D) (y i)=0) :
    let inv := fun t D=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0
    (∀ E,good E→RealConverges (fun t=>inv t E) (ω E)) →
    (∀ E,good E→∀ j,RealConverges (fun t=>inv t E*Z t E j) (v E j)) →
    let M := appendReservedOwner (A r) D
    let B := fun (i : Fin 4)=>A (spare_four_of_fiveSevenResidual r i)
    ∃ σ : Nat→Nat,StrictSteps σ ∧ ∃ γ : Nat→Fin 3→R,
      (∀ t i,0<γ t i) ∧ (∀ t,finSum (γ t)=1) ∧
      HasTargetDotEdges (4+f) (fun t=>Fin.cases (coordinates (fun i=>Z (σ t) (M i)) (γ t))
        (Fin.addCases (fun i=>coordinates (fun j=>Z (σ t) (B i j)) ((pk (spare_four_of_fiveSevenResidual r i)).α (σ t)))
          (fun i=>Z (σ t) (F i)))) := by
  intro inv wL vL M B
  let ix := spare_four_of_fiveSevenResidual r
  have nr i := spare_four_of_five_avoidsSevenResidual r i
  have rex {i j : Fin 4} (e : ix i=ix j) : i=j := spare_four_of_five_injectiveSevenResidual r _ _ e
  obtain ⟨J,γ,γp,γm,rates,p1,p2⟩ := divergent_pair_with_regular_singleton_first_merge_sevenResidual
    W W0 WL Z o good s K H Q S G K0 frame (A r) D (ag r) dg (ai r) (da r)
    v ω dz (pk r) (cA r) (cp r) (opp r) wz c cpos vo (ep r) dp (ED0 r) wL vL
  let η := fun t=>t+J
  have es : StrictSteps η := fun t=>Nat.add_lt_add_right (Nat.lt_succ_self t) J
  let Hη := fun (f : Nat→R) (c : R) (h : RealConverges f c)=>limit_along_strict_steps f c h η es
  let fr := physical_mixed_frame_along_strict_steps Z W o good s K H Q S G η es frame
  let pc := fun i=>(pk (ix i)).rebase η es
  let E : Fin 2→Fin (n+7)→R := Fin.cases (v (A r 1)) (fun _ : Fin 1=>v D)
  have goodM i : good (M i) := Fin.addCases (m:=2) (n:=1) (motive:=fun i=>good (M i))
    (fun j=>by simpa only [M,append_reserved_owner_left] using ag r j)
    (fun j=>by simpa only [M,append_reserved_owner_right] using dg) i
  have inj : Function.Injective M := append_reserved_owner_injective _ _ (ai r) (fun i=>Ne.symm (da r i))
  have disM X (ca : ∀ i,X≠A r i) (cd : X≠D) j : X≠M j :=
    Fin.addCases (m:=2) (n:=1) (motive:=fun j=>X≠M j)
      (fun i=>by simpa only [M,append_reserved_owner_left] using ca i)
      (fun i=>by simpa only [M,append_reserved_owner_right] using cd) j
  have EE t i : dot (E i) (orthogonalResidual (W (η t)) (frame.2.2.2.2.2.2.2.1 (η t))
      (coordinates (fun i=>Z (η t) (M i)) (γ t)))=0 :=
    Fin.cases (motive:=fun i=>dot (E i) (orthogonalResidual (W (η t)) (frame.2.2.2.2.2.2.2.1 (η t))
      (coordinates (fun i=>Z (η t) (M i)) (γ t)))=0) (p1 t) (fun _=>p2 t) i
  obtain ⟨δ,ds,P,Ω,x,Ω0,mx,xW,xE,xB,ΩL,xL,_,rel⟩ := antipodal_family_with_compact_probed_merge_sevenResidual
    (fun t=>W (η t)) W0 (fun i j=>Hη _ _ (WL i j)) (fun t=>Z (η t)) o
    good (fun t=>s (η t)) K H Q S G (fun t=>sp _) fr M goodM inj γ γp γm rates
    E B (fun i=>ag (ix i)) (fun i j=>disM _ (dis (ix i) r (nr i) j) (Ne.symm (da (ix i) j)))
    (fun i j h=>dis _ _ (fun e=>h (rex e))) v ω (fun i=>az (ix i)) (fun i=>l (ix i))
    (fun i=>lp (ix i)) (fun i=>lz (ix i)) pc F fg (fun i=>disM _ (fa i r) (Ne.symm (df i)))
    (fun i j=>fa i (ix j)) fi EE (fun D h=>Hη _ _ (wL D h)) (fun D h j=>Hη _ _ (vL D h j))
  let ψ := fun t=>η (δ t)
  have ps : StrictSteps ψ := strict_steps_compose_sequences η δ es ds
  let Hψ := fun (f : Nat→R) (c : R) (h : RealConverges f c)=>limit_along_strict_steps f c h ψ ps
  let U := fun t=>coordinates (fun i=>Z (ψ t) (M i)) (γ (δ t))
  let W₄ := joinVectors E0 (fun _ : Fin 1=>v D)
  have E₄I : CoordinateIndependent W₄ :=
    AwgnFieldProjection.independent_orthogonal_join _ _ EI (one_row_independent_of_positive _ dp) (fun i _=>ED i)
  have geo := physical_mixed_frame_limit_geometry W W0 WL Z o good s K H Q S G frame
  have normal D0 (h : good D0) i : dot (W0 i) (v D0)=0 :=
    geo.2.1 _ h _ (fun t=>inv t D0) (fun _=>le_of_lt (compact_weight_positive _ _))
      (fun _=>compact_weight_profile_mass _ _) (vL _ h) i
  have N₄ i j : dot (W0 i) (W₄ j)=0 := Fin.addCases (m:=5) (n:=1) (motive:=fun j=>dot (W0 i) (W₄ j)=0)
    (fun j=>by simpa only [W₄,joinVectors,Fin.addCases_left,Eeq] using normal _ (ag j 1) i)
    (fun _=>by simpa only [W₄,joinVectors,Fin.addCases_right] using normal _ dg i) j
  have xN j : dot (E0 j) x=0 := by
    rw [Eeq]
    rcases spare_four_of_five_coversSevenResidual r j with h|⟨i,h⟩
    · simpa only [h,E,Fin.cases_zero] using xE 0
    · rw [h]
      exact xB i 1
  have xxD : dot (v D) x=0 := xE 1
  have e4 (z : Fin (n+7)→R) (e : ∀ i,dot (E0 i) z=0) (p : dot (v D) z=0) j : dot (W₄ j) z=0 :=
    Fin.addCases (m:=5) (n:=1) (motive:=fun j=>dot (W₄ j) z=0)
      (fun i=>by simpa only [W₄,joinVectors,Fin.addCases_left] using e i)
      (fun _=>by simpa only [W₄,joinVectors,Fin.addCases_right] using p) j
  let raw : Nat→Fin ((4+f)+1)→Fin (n+7)→R := fun t=>Fin.cases (U t)
    (Fin.addCases (fun i=>coordinates (fun j=>Z (ψ t) (B i j)) ((pk (ix i)).α (ψ t))) (fun i=>Z (ψ t) (F i)))
  let qB := fun t i=>orthogonalResidual (fun j=>W (ψ t) ((pk (ix i)).p j))
    ((pk (ix i)).h (ψ t)) (coordinates (fun j=>Z (ψ t) (B i j)) ((pk (ix i)).α (ψ t)))
  let proj : Nat→Fin ((4+f)+1)→Fin (n+7)→R := fun t=>Fin.cases (P t) (Fin.addCases (qB t) (fun i=>Z (ψ t) (F i)))
  let V : Fin ((4+f)+1)→Fin (n+7)→R := Fin.cases x (Fin.addCases (fun i=>(pk (ix i)).val) y)
  let ww : Nat→Fin ((4+f)+1)→R := fun t=>Fin.cases
    (compactSiteWeight (fun _ : Fin 1=>P t) 0)
    (Fin.addCases (fun i=>compactSiteWeight (fun _ : Fin 1=>qB t i) 0) (fun _ : Fin f=>(1:R)))
  let ww0 : Fin ((4+f)+1)→R := Fin.cases Ω (Fin.addCases (fun i=>(pk (ix i)).weight) (fun _ : Fin f=>(1:R)))
  have PW i j : dot (W0 j) (V i)=0 := by
    refine Fin.cases (motive:=fun i=>dot (W0 j) (V i)=0) (xW j) ?_ i
    intro i
    refine Fin.addCases (motive:=fun i=>dot (W0 j) (V i.succ)=0) ?_ ?_ i
    · intro k
      simpa only [V,Fin.cases_succ,Fin.addCases_left] using (pk (ix k)).Wval j
    · intro k
      simpa only [V,Fin.cases_succ,Fin.addCases_right] using geo.2.2 _ (fg k) _ (yf k) j
  have PE i j : dot (W₄ j) (V i)=0 := by
    refine Fin.cases (motive:=fun i=>dot (W₄ j) (V i)=0) (e4 x xN xxD j) ?_ i
    intro i
    refine Fin.addCases (motive:=fun i=>dot (W₄ j) (V i.succ)=0) ?_ ?_ i
    · intro k
      simpa only [V,Fin.cases_succ,Fin.addCases_left] using e4 _ (be (ix k) (nr k)) (bd _ (nr k)) j
    · intro k
      simpa only [V,Fin.cases_succ,Fin.addCases_right] using e4 _ (ye k) (yd k) j
  have tp t i : 0<ww t i := by
    refine Fin.cases (motive:=fun i=>0<ww t i) (compact_weight_positive _ _) ?_ i
    intro i
    refine Fin.addCases (motive:=fun i=>0<ww t i.succ) ?_ ?_ i
    · intro j;simpa only [ww,Fin.cases_succ,Fin.addCases_left] using compact_weight_positive (fun _ : Fin 1=>qB t j) 0
    · intro j;simp only [ww,Fin.cases_succ,Fin.addCases_right];grind only
  have tailp (i : Fin (4+f)) : 0<ww0 i.succ := Fin.addCases (motive:=fun i=>0<ww0 i.succ)
    (fun j=>by simpa only [ww0,Fin.cases_succ,Fin.addCases_left] using pos (ix j) (nr j))
    (fun _=>by simp only [ww0,Fin.cases_succ,Fin.addCases_right];grind only) i
  have totp i : 0≤ww0 i := Fin.cases (motive:=fun i=>0≤ww0 i) Ω0 (fun j=>le_of_lt (tailp j)) i
  have nz : ww0 0=0→∃ j,V 0 j≠0 := by
    intro h
    by_cases H : ∃ j,x j≠0
    · exact H
    · have E : x=(fun _=>0) := funext (fun j=>Classical.byContradiction (fun e=>H ⟨j,e⟩))
      change Ω=0 at h
      rw [h,E] at mx
      simp [coordSize,realAbs,AwgnFieldProjection.finSum_zero] at mx
      grind only
  have wl i : RealConverges (fun t=>ww t i) (ww0 i) := by
    refine Fin.cases (motive:=fun i=>RealConverges (fun t=>ww t i) (ww0 i)) ΩL ?_ i
    intro j
    refine Fin.addCases (motive:=fun j=>RealConverges (fun t=>ww t j.succ) (ww0 j.succ)) ?_ ?_ j
    · intro p
      simpa only [ww,ww0,Fin.cases_succ,Fin.addCases_left,qB,B,ix,id] using Hψ _ _ ((pk (ix p)).weightL)
    · intro q
      simpa only [ww,ww0,Fin.cases_succ,Fin.addCases_right] using limit_const (1:R)
  have pl i j : RealConverges (fun t=>ww t i*proj t i j) (V i j) := by
    refine Fin.cases (motive:=fun i=>RealConverges (fun t=>ww t i*proj t i j) (V i j)) (xL j) ?_ i
    intro k
    refine Fin.addCases (motive:=fun k=>RealConverges (fun t=>ww t k.succ*proj t k.succ j) (V k.succ j)) ?_ ?_ k
    · intro p
      simpa only [ww,proj,V,Fin.cases_succ,Fin.addCases_left,qB,B,ix,id] using Hψ _ _ ((pk (ix p)).valL j)
    · intro p
      simpa only [ww,proj,V,Fin.cases_succ,Fin.addCases_right,Lean.Grind.Semiring.one_mul] using Hψ _ _ (yf p j)
  exact ⟨ψ,ps,(fun t=>γ (δ t)),(fun t i=>γp _ i),(fun t=>γm _),
    post_merge_only_first_divergence_line_targetsSevenResidual raw proj K ww ww0 V W0 W₄ geo.1 E₄I N₄ PW PE
      (by omega) tp totp tailp nz wl pl rel⟩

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
