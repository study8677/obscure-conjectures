import AWGNFourteenthFivePairSelectors
import AWGNPairCoveringRebaseUniversalResidual
import AWGNTenthActualFourPairsSingletonEnergy
import AWGNPairGuardActivationHistorySeven
import AWGNSimplexFamilyProbedMergeCompactPolar
import AWGNPreparedFamilyRelativeScores
import AWGNPreparedFamilyZeroTargetEdges
import AWGNPostMergeRankOneAllRoutesSeven
import AWGNEighthActualThreePairsSingletonEnergy

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent joinVectors)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 12000000 in
theorem five_pairs_after_guard_absorption_history_line_routes_seven {m n f : Nat}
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
    (r : Fin 5) (wz : (pk r).weight=0)
    (c : R) (cpos : 0<c) (vo : ∀ j,(pk r).val j= -(c*v D j))
    (be : ∀ i,i≠r→∀ j,dot (E0 j) (pk i).val=0)
    (bd : ∀ i,i≠r→dot (v D) (pk i).val=0)
    (ye : ∀ i j,dot (E0 j) (y i)=0) (yd : ∀ i,dot (v D) (y i)=0) :
    let inv := fun t D=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0
    (∀ E,good E→RealConverges (fun t=>inv t E) (ω E)) →
    (∀ E,good E→∀ j,RealConverges (fun t=>inv t E*Z t E j) (v E j)) →
    let M := appendReservedOwner (A r) D
    let B := fun (i : Fin 4)=>A (spare_four_of_fiveSevenResidual r i)
    let E := joinVectors (fun _ : Fin 1=>v (A r 1)) (fun _ : Fin 1=>v D)
    ∃ act : ActivatedSimplexGuards W Z o good s K H Q S G frame M E,
      ∃ δ,StrictSteps δ ∧
      let σ := fun t=>act.σ (δ t)
      let γ := fun t=>act.θ (δ t)
      let UA := fun t=>coordinates (fun i=>Z (σ t) (M i)) (γ t)
      let UB := fun t i=>coordinates (fun j=>Z (σ t) (B i j)) ((pk (spare_four_of_fiveSevenResidual r i)).α (σ t))
      let Raw : Nat→Fin ((4+f)+1)→Fin (n+7)→R := fun t=>Fin.cases (UA t) (Fin.addCases (UB t) (fun i=>Z (σ t) (F i)))
      HasTargetDotEdges (4+f) Raw ∨
      ∃ head : PreparedBlockCrossBudget (fun t=>W (σ t)) (fun t=>Z (σ t)) o good (fun t=>s (σ t)) K S M γ,
        let P := fun t=>orthogonalResidual (fun i=>W (σ t) (head.p i)) (head.hp t) (UA t)
        ∃ (Ω : R) (x : Fin (n+7)→R), Ω+coordSize x=1 ∧
        RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>P t) 0) Ω ∧
        (∀ j,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>P t) 0*P t j) (x j)) ∧
        (∀ j,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>P t) 0*
          orthogonalResidual (W (σ t)) (frame.2.2.2.2.2.2.2.1 (σ t)) (UA t) j) (x j)) ∧
        let ResB := fun t i=>orthogonalResidual (fun j=>W (σ t) ((pk (spare_four_of_fiveSevenResidual r i)).p j))
          ((pk (spare_four_of_fiveSevenResidual r i)).h (σ t)) (UB t i)
        let Proj : Nat→Fin ((4+f)+1)→Fin (n+7)→R := fun t=>Fin.cases (P t) (Fin.addCases (ResB t) (fun i=>Z (σ t) (F i)))
        let V : Fin ((4+f)+1)→Fin (n+7)→R := Fin.cases x (Fin.addCases (fun i=>(pk (spare_four_of_fiveSevenResidual r i)).val) y)
        let g : Fin ((4+f)+1)→R := Fin.cases Ω (Fin.addCases (fun i=>(pk (spare_four_of_fiveSevenResidual r i)).weight) (fun _ : Fin f=>1))
        (∀ i j,i≠j→RelativeScoreTail (fun t=>dot (Raw t i) (Raw t j)) (fun t=>dot (Proj t i) (Proj t j)) K) ∧
        ∃ i j,i≠j ∧ g i=0 ∧ g j=0 ∧
          (∃ r:R,0<r ∧ ∀ a,V i a+r*V j a=0) ∧ (∀ l,l≠i→l≠j→0<g l ∧ V l=(fun _=>0)) := by
  intro inv wL vL M B E
  let ix := spare_four_of_fiveSevenResidual r
  have nr i := spare_four_of_five_avoidsSevenResidual r i
  have rex {i j : Fin 4} (e : ix i=ix j) : i=j := spare_four_of_five_injectiveSevenResidual r _ _ e
  obtain ⟨act⟩ := pair_guard_activation_history_seven W W0 WL Z o good s K H Q S G K0 sp frame (A r) (ag r)
    (ai r) D dg (da r) v ω dz (pk r) wz (cA r) (cp r) (opp r) (ep r) dp (ED0 r) c cpos vo wL vL
  let η := act.σ
  have es := act.ss
  let γ := act.θ
  have γp := act.tp
  have γm := act.tm
  have rates := act.rate
  let Hη := fun (f : Nat→R) (c : R) (h : RealConverges f c)=>limit_along_strict_steps f c h η es
  let fr := physical_mixed_frame_along_strict_steps Z W o good s K H Q S G η es frame

  have goodM i : good (M i) := Fin.addCases (m:=2) (n:=1) (motive:=fun i=>good (M i))
    (fun j=>by simpa only [M,append_reserved_owner_left] using ag r j)
    (fun j=>by simpa only [M,append_reserved_owner_right] using dg) i
  have inj : Function.Injective M := append_reserved_owner_injective _ _ (ai r) (fun i=>Ne.symm (da r i))
  have disM X (ca : ∀ i,X≠A r i) (cd : X≠D) j : X≠M j :=
    Fin.addCases (m:=2) (n:=1) (motive:=fun j=>X≠M j)
      (fun i=>by simpa only [M,append_reserved_owner_left] using ca i)
      (fun i=>by simpa only [M,append_reserved_owner_right] using cd) j
  obtain ⟨rrows,owner,loc,po,pi,co,_,hp⟩ :=
    selected_union_owner_frame (fun t=>W (η t)) fr.2.2.2.2.2.2.2.1 o M
      (fun k : Fin 0=>Fin.elim0 k) (fun k=>Fin.elim0 k)
  have disB (i : Fin 4) (j : Fin 2) : ∀ k,B i j≠M k := disM _ (dis (ix i) r (spare_four_of_five_avoidsSevenResidual r i) j) (Ne.symm (da (ix i) j))
  obtain ⟨δ,ds,Ω,x,Ω0,mx,xW,xE,xB,_,ΩL,xL,loss,ax,coeff,coeff0,cL,l0,a0,lL,aL,ext,axs,budget,xG⟩ :=
    simplex_family_probed_merge_compact_polar (fun _ : Fin 4=>1) (fun t=>W (η t)) W0 (fun i j=>Hη _ _ (WL i j))
      (fun t=>Z (η t)) o good (fun t=>s (η t)) K H Q S G (fun t=>sp _) fr M goodM (fun _ _ e=>inj e)
      owner loc pi po co hp γ γp γm rates E B (fun i=>ag (ix i)) disB v ω (fun i=>az (ix i))
      (fun i=>l (ix i)) (fun i=>lp (ix i)) (fun i=>lz (ix i))
      (fun i : Fin 0=>Fin.elim0 i) (fun i=>Fin.elim0 i) (fun i=>Fin.elim0 i) (fun i=>Fin.elim0 i)
      act.probe (fun D h=>Hη _ _ (wL D h)) (fun D h j=>Hη _ _ (vL D h j))
  let ψ := fun t=>η (δ t)
  have ps : StrictSteps ψ := strict_steps_compose_sequences η δ es ds
  let Hψ := fun (f : Nat→R) (c : R) (h : RealConverges f c)=>limit_along_strict_steps f c h ψ ps
  let U := fun t=>coordinates (fun i=>Z (ψ t) (M i)) (γ (δ t))
  let head : PreparedBlockCrossBudget (fun t=>W (ψ t)) (fun t=>Z (ψ t)) o good (fun t=>s (ψ t)) K S M
      (fun t=>γ (δ t)) := ⟨rrows,owner,loc,po,(fun t=>hp (δ t)),loss,ax,coeff,l0,a0,coeff0,lL,aL,cL,ext,axs,budget⟩
  let P := fun t=>orthogonalResidual (fun i=>W (ψ t) (head.p i)) (head.hp t) (U t)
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
    · simpa only [h,E,joinVectors,Fin.addCases_left] using xE (Fin.castAdd 1 (0:Fin 1))
    · rw [h]
      exact xB i 1
  have xxD : dot (v D) x=0 := by simpa only [E,joinVectors,Fin.addCases_right] using xE (Fin.natAdd 1 (0:Fin 1))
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
  let ar : Fin 5→Nat := Fin.cases 3 (fun _ : Fin 4=>2)
  let AA : (i : Fin 5)→Fin (ar i)→CentroidBlock m := Fin.cases (motive:=fun i=>Fin (ar i)→CentroidBlock m) M B
  let lam : Nat→(i : Fin 5)→Fin (ar i)→R := fun t=>Fin.cases (motive:=fun i=>Fin (ar i)→R)
    (γ (δ t)) (fun i=>(pk (ix i)).α (ψ t))
  let pp : ∀ i,PreparedBlockCrossBudget (fun t=>W (ψ t)) (fun t=>Z (ψ t)) o good (fun t=>s (ψ t)) K S
    (AA i) (fun t=>lam t i) := Fin.cases (motive:=fun i=>PreparedBlockCrossBudget _ _ o good _ K S (AA i) (fun t=>lam t i))
      head (fun i=>((simplex_covering_from_opposite_pair_sevenResidual (pk (ix i)) (cA (ix i)) (opp (ix i))).rebase ψ ps).asCrossBudget (fun t=>sp _))
  have aag i : ∀ j,good (AA i j) := Fin.cases (motive:=fun i=>∀ j,good (AA i j)) goodM (fun i=>ag (ix i)) i
  have dsj i j (ne : i≠j) : ∀ a b,AA i a≠AA j b := by
    revert ne
    refine Fin.cases (motive:=fun i=>i≠j→∀ a b,AA i a≠AA j b) ?_ ?_ i
    · exact Fin.cases (motive:=fun j=>0≠j→∀ a b,AA 0 a≠AA j b)
        (fun h=>(h rfl).elim) (fun j _ a b=>Ne.symm (disB j b a)) j
    · intro i
      exact Fin.cases (motive:=fun j=>i.succ≠j→∀ a b,AA i.succ a≠AA j b)
        (fun _=>disB i) (fun j h=>dis _ _ (fun eq=>h (congrArg Fin.succ (rex eq)))) j
  have lap t i : ∀ j,0≤lam t i j := Fin.cases (motive:=fun i=>∀ j,0≤lam t i j)
    (fun j=>le_of_lt (γp _ _)) (fun i j=>le_of_lt ((pk (ix i)).ap _ _)) i
  have lamass t i : finSum (lam t i)=1 := Fin.cases (motive:=fun i=>finSum (lam t i)=1)
    (γm _) (fun i=>(pk (ix i)).am _) i
  have fA i j : ∀ u,F i≠AA j u := Fin.cases (motive:=fun j=>∀ u,F i≠AA j u)
    (disM _ (fa i r) (Ne.symm (df i))) (fun j=>fa i (ix j)) j
  have pre := prepared_block_family_relative_scores ar (fun t=>W (ψ t)) (fun t=>Z (ψ t)) o good
    (fun t=>s (ψ t)) K S (fun t=>sp _) AA aag dsj lam lap lamass pp F fg fA
    (fun t i j ne=>frame.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 _ _ _ (fg i) (fg j) (fun e=>ne (fi e)))
  have κn : (5+f)=(4+f)+1 := by omega
  let cast := Fin.cast κn.symm
  have aux i j (ne : i≠j) : RelativeScoreTail
      (fun t=>dot (raw t i) (raw t j)) (fun t=>dot (proj t i) (proj t j)) K := by
    let m : Nat→Fin (5+f)→Fin (n+7)→R := fun t=>Fin.addCases (fun i=>coordinates (fun j=>Z (ψ t) (AA i j)) (lam t i)) (fun i=>Z (ψ t) (F i))
    let v' : Nat→Fin (5+f)→Fin (n+7)→R := fun t=>Fin.addCases (fun i=>orthogonalResidual (fun j=>W (ψ t) ((pp i).p j)) ((pp i).hp t)
      (coordinates (fun j=>Z (ψ t) (AA i j)) (lam t i))) (fun i=>Z (ψ t) (F i))
    have mEq t : raw t=(fun i=>m t (cast i)) := by
      have fn : (fun i=>coordinates (fun j=>Z (ψ t) (AA i j)) (lam t i))=Fin.cases (U t)
          (fun i=>coordinates (fun j=>Z (ψ t) (B i j)) ((pk (ix i)).α (ψ t))) := by
        funext i
        exact Fin.cases (motive:=fun i=>coordinates (fun j=>Z (ψ t) (AA i j)) (lam t i)=
          Fin.cases (U t) (fun i=>coordinates (fun j=>Z (ψ t) (B i j)) ((pk (ix i)).α (ψ t))) i) rfl (fun _=>rfl) i
      funext i
      simpa only [raw,m,cast,fn] using (first_group_then_tail (U t)
        (fun i=>coordinates (fun j=>Z (ψ t) (B i j)) ((pk (ix i)).α (ψ t))) (fun i=>Z (ψ t) (F i)) κn.symm i).symm
    have pEq t : proj t=(fun i=>v' t (cast i)) := by
      have fn : (fun i=>orthogonalResidual (fun j=>W (ψ t) ((pp i).p j)) ((pp i).hp t)
          (coordinates (fun j=>Z (ψ t) (AA i j)) (lam t i)))=Fin.cases (P t) (qB t) := by
        funext i
        exact Fin.cases (motive:=fun i=>orthogonalResidual (fun j=>W (ψ t) ((pp i).p j)) ((pp i).hp t)
          (coordinates (fun j=>Z (ψ t) (AA i j)) (lam t i))=Fin.cases (P t) (qB t) i) rfl (fun _=>rfl) i
      funext i
      simpa only [proj,v',cast,fn] using (first_group_then_tail (P t) (qB t) (fun i=>Z (ψ t) (F i)) κn.symm i).symm
    simpa only [mEq,pEq,m,v'] using pre (cast i) (cast j) (fun e=>ne (Fin.ext (congrArg (fun k : Fin (5+f)=>k.val) e)))
  have rel := aux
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
  have totp i : 0≤ww0 i := Fin.cases (motive:=fun i=>0≤ww0 i) Ω0
    (fun a=>Fin.addCases (motive:=fun j=>0≤ww0 j.succ)
      (fun j=>by simpa only [ww0,Fin.cases_succ,Fin.addCases_left] using (pk (ix j)).weight0)
      (fun _=>by simp only [ww0,Fin.cases_succ,Fin.addCases_right];grind only) a) i
  have nz i : ww0 i=0→∃ j,V i j≠0 := by
    refine Fin.cases (motive:=fun i=>ww0 i=0→∃ j,V i j≠0) ?_ ?_ i
    · intro h
      by_cases H : ∃ j,x j≠0
      · exact H
      · have E : x=(fun _=>0) := funext (fun j=>Classical.byContradiction (fun e=>H ⟨j,e⟩))
        change Ω=0 at h
        rw [h,E] at mx
        simp [coordSize,realAbs,AwgnFieldProjection.finSum_zero] at mx
        grind only
    · intro k
      refine Fin.addCases (motive:=fun j=>ww0 j.succ=0→∃ l,V j.succ l≠0) ?_ ?_ k
      · intro j h
        have hz : (pk (ix j)).weight=0 := by simpa only [ww0,Fin.cases_succ,Fin.addCases_left] using h
        apply Classical.byContradiction
        intro z
        have eq : (pk (ix j)).val=(fun _=>0) := funext (fun l=>Classical.byContradiction (fun no=>z ⟨l,by simpa only [V,Fin.cases_succ,Fin.addCases_left] using no⟩))
        have H := (pk (ix j)).mass
        rw [hz,eq] at H
        simp [coordSize,realAbs,AwgnFieldProjection.finSum_zero] at H
        grind only
      · intro j h
        have hz : (1:R)=0 := by simpa only [ww0,Fin.cases_succ,Fin.addCases_right] using h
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
  refine ⟨act,δ,ds,?_⟩
  rcases post_merge_rank_one_all_routes_seven raw proj K ww ww0 V W0 W₄ geo.1 E₄I N₄ PW PE
    (by omega) tp totp nz wl pl rel with ed|remain
  · exact Or.inl ed
  · exact Or.inr ⟨head,Ω,x,mx,ΩL,xL,xG,rel,remain⟩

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
