import AWGNFourteenthSecondaryMacrosSpareTerminalSevenResidual

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum joinVectors CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

def FourteenthLowFamilyLabelsSevenResidual.activatesTwoSites {m n f h : Nat} {base : List (CentroidBlock m)}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h) (i : Fin B.q) (d l : Fin B.b) :
    Fin (((B.k i+1)+1)+1)→CentroidBlock m := Fin.addCases (B.activatesOneSites i d) (fun _ : Fin 1=>B.D l)

def FourteenthLowFamilyLabelsSevenResidual.activatesTwoProbes {m n f h : Nat} {base : List (CentroidBlock m)}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h) (i : Fin B.q) (d l : Fin B.b) :
    Fin ((B.k i+1)+1)→Fin (n+7)→R := joinVectors (B.activatesOneProbes i d) (fun _ : Fin 1=>v (B.D l))

structure LowTwoGuardHistorySevenResidual {m n f h : Nat} {base : List (CentroidBlock m)}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h) (i j : Fin B.q) (d l : Fin B.b)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (y : Fin f→Fin (n+7)→R) where
  stage : ActivatedSimplexGuards P.W Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame
    (B.activatesTwoSites i d l) (B.activatesTwoProbes i d l)
  mem : ∀ a,B.activatesTwoSites i d l a∈base
  inj : Function.Injective (B.activatesTwoSites i d l)
  fdis : ∀ k a,B.F k≠B.activatesTwoSites i d l a
  jdis : ∀ k a,B.A j k≠B.activatesTwoSites i d l a
  pInd : CoordinateIndependent (B.activatesTwoProbes i d l)
  pW : ∀ w a,dot (P.W0 w) (B.activatesTwoProbes i d l a)=0
  pY : ∀ a u,dot (B.activatesTwoProbes i d l a) (y u)=0
  pJ : ∀ a,dot (B.activatesTwoProbes i d l a) (P.cov j).pk.val=0
  pTail : ∀ a u,dot (B.activatesTwoProbes i d l a) (v (B.A j u))=0

set_option maxHeartbeats 47000000 in
theorem LowOneGuardInitialActivationSevenResidual.old_absorbs_spare {m n f h : Nat} {base : List (CentroidBlock m)}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    {B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h} {i j : Fin B.q} {d : Fin B.b}
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    {P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l} {y : Fin f→Fin (n+7)→R}
    (H : LowOneGuardInitialActivationSevenResidual B i j d P y) (l : Fin B.b) (dl : d≠l)
    (r : R) (rp : 0<r) (relA : ∀ u,(P.cov i).pk.val u+r*v (B.D d) u=0)
    (σ : Nat→Nat) (ss : StrictSteps σ) (x : Fin (n+7)→R)
    (D : PreparedBlockCrossBudget (fun t=>P.W (H.stage.σ (σ t))) (fun t=>Z (H.stage.σ (σ t))) P.o
        (fun D=>D∈base) (fun t=>s (H.stage.σ (σ t))) K P.S (B.activatesOneSites i d) (fun t=>H.stage.θ (σ t)))
    (c : R) (cp : 0<c) (anti : ∀ j,x j+c*v (B.D l) j=0) (mass : coordSize x=1)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j)) :
    let ρ := fun t=>H.stage.σ (σ t)
    let U := fun t=>coordinates (fun u=>Z (ρ t) (B.activatesOneSites i d u)) (H.stage.θ (σ t))
    let pr := fun t=>orthogonalResidual (fun u=>P.W (ρ t) (D.p u)) (D.hp t) (U t)
    let w := fun t=>compactSiteWeight (fun _ : Fin 1=>pr t) 0
    RealConverges w 0 → (∀ j,RealConverges (fun t=>w t*pr t j) (x j)) →
    (∀ j,RealConverges (fun t=>w t*orthogonalResidual (P.W (ρ t)) (P.frame.2.2.2.2.2.2.2.1 (ρ t)) (U t) j) (x j)) →
    Nonempty (LowTwoGuardHistorySevenResidual B i j d l P y) := by
  intro ρ U pr w wL xL xG
  classical
  let A := B.activatesOneSites i d
  let E := B.activatesOneProbes i d
  let C := B.D l
  let e := v C
  let V : Fin 1→Fin (n+7)→R := fun _=>e
  let C1 : Fin 1→CentroidBlock m := fun _=>C
  let M := B.activatesTwoSites i d l
  let T := B.activatesTwoProbes i d l
  let good := fun D=>D∈base
  have rs : StrictSteps ρ := strict_steps_compose_sequences H.stage.σ σ H.stage.ss ss
  let Lρ := fun (u : Nat→R) (c : R) (P : RealConverges u c)=>limit_along_strict_steps u c P ρ rs
  let Lσ := fun (u : Nat→R) (c : R) (P : RealConverges u c)=>limit_along_strict_steps u c P σ ss
  let W := fun t=>P.W (ρ t)
  let Z' := fun t=>Z (ρ t)
  let s' := fun t=>s (ρ t)
  let fr := physical_mixed_frame_along_strict_steps Z P.W P.o good s K P.H P.Q P.S P.G ρ rs P.frame
  let α := fun t=>H.stage.θ (σ t)
  let g := fun t=>H.stage.g (σ t)
  let Cal := fun t=>H.stage.Cal (σ t)
  let gD := fun t=>compactSiteWeight (fun _ : Fin 1=>Z t C) 0
  have gL : RealConverges gD 0 := B.dz l ▸ P.iw _ (B.dm l)
  have gp t : 0<gD t := compact_weight_positive _ _
  have vd k : dot (P.cov k).pk.val e≤0 := by
    let p := (P.cov k).pk
    let V := fun t=>coordinates (fun i=>Z t (B.A k i)) (p.α t)
    let Pr := fun t=>orthogonalResidual (fun i=>P.W t (p.p i)) (p.h t) (V t)
    let q := fun t=>compactSiteWeight (fun _ : Fin 1=>Pr t) 0
    exact normalized_relative_pair_score_nonpositive _ Pr (fun t=>Z t C) q gD K p.weight 0 p.val e
      (covering_simplex_external_relative p C (B.dm l) (B.da l k))
      (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>le_of_lt (gp _)) p.weightL gL
      (by rw [AwgnFieldToolkit.mul_zero]) p.valL (P.iv _ (B.dm l))
  have vOr : dot (v (B.D d)) e=0 := by
    have E : (P.cov i).pk.val=(fun u=>(-r)*v (B.D d) u) := by funext u;have H:=relA u;grind only
    have H := vd i
    rw [E,dot_scale_left_real] at H
    have P : r*(-dot (v (B.D d)) e)≤r*0 := by
      rwa [AwgnFieldToolkit.mul_zero,show r*(-dot (v (B.D d)) e)=(-r)*dot (v (B.D d)) e from by grind only]
    have T := positive_scale_le_cancel rp P
    have B := B.doff d l dl
    grind only
  have Ee a : dot (E a) e=0 := Fin.addCases (motive:=fun a=>dot (E a) e=0)
    (fun a=>by simpa only [E,FourteenthLowFamilyLabelsSevenResidual.activatesOneProbes,joinVectors,Fin.addCases_left] using B.ed i a.succ l)
    (fun _=>by simpa only [E,FourteenthLowFamilyLabelsSevenResidual.activatesOneProbes,joinVectors,Fin.addCases_right] using vOr) a
  have xn : ∃ j,x j≠0 := by
    apply Classical.byContradiction
    intro no
    have E : x=(fun _=>0) := funext (fun j=>Classical.byContradiction (fun nz=>no ⟨j,nz⟩))
    rw [E] at mass
    simp [coordSize,realAbs,AwgnFieldProjection.finSum_zero] at mass
    grind only
  have en : ∃ j,e j≠0 := by
    obtain ⟨j,xn⟩ := xn
    refine ⟨j,fun he=>?_⟩
    have H := anti j
    change x j+c*e j=0 at H
    rw [he,AwgnFieldToolkit.mul_zero,AwgnFieldToolkit.add_zero] at H
    exact xn H
  have ep : 0<dot e e := by
    obtain ⟨j,en⟩ := en
    have Z := AwgnFieldProjection.dot_self_nonneg e
    apply Classical.byContradiction
    intro non
    exact en (AwgnFieldProjection.dot_self_eq_zero _ (by grind only) j)
  have EI : CoordinateIndependent T := AwgnFieldProjection.independent_orthogonal_join _ _ H.pInd
    (one_row_independent_of_positive e ep) (fun a _=>Ee a)
  have geom := physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o good s K P.H P.Q P.S P.G P.frame
  have eW k : dot (P.W0 k) e=0 := geom.2.1 _ (B.dm l) _ _ (fun _=>le_of_lt (gp _))
    (fun _=>compact_weight_profile_mass _ _) (P.iv _ (B.dm l)) k
  have TW k a : dot (P.W0 k) (T a)=0 := Fin.addCases (motive:=fun a=>dot (P.W0 k) (T a)=0)
    (fun a=>by simpa only [T,FourteenthLowFamilyLabelsSevenResidual.activatesTwoProbes,joinVectors,Fin.addCases_left] using H.pW k a)
    (fun _=>by simpa only [T,FourteenthLowFamilyLabelsSevenResidual.activatesTwoProbes,joinVectors,Fin.addCases_right] using eW k) a
  have CA a : C≠A a := Fin.addCases (motive:=fun a=>C≠A a)
    (fun a=>by simpa only [A,FourteenthLowFamilyLabelsSevenResidual.activatesOneSites,Fin.addCases_left] using B.da l i a)
    (fun _=>by simpa only [A,FourteenthLowFamilyLabelsSevenResidual.activatesOneSites,Fin.addCases_right,C] using
      (show B.D l≠B.D d from fun eq=>dl (B.di eq.symm))) a
  have Mm a : M a∈base := Fin.addCases (motive:=fun a=>M a∈base)
    (fun a=>by simpa only [M,FourteenthLowFamilyLabelsSevenResidual.activatesTwoSites,Fin.addCases_left] using H.mem a)
    (fun _=>by simpa only [M,FourteenthLowFamilyLabelsSevenResidual.activatesTwoSites,Fin.addCases_right] using B.dm l) a
  have Mi : Function.Injective M := fin_join_injective_disjoint A C1 H.inj (fun _ _ _=>Subsingleton.elim _ _)
    (fun a _=>Ne.symm (CA a))
  have Mf k a : B.F k≠M a := Fin.addCases (motive:=fun a=>B.F k≠M a)
    (fun a=>by simpa only [M,FourteenthLowFamilyLabelsSevenResidual.activatesTwoSites,Fin.addCases_left] using H.fdis k a)
    (fun _=>by simpa only [M,FourteenthLowFamilyLabelsSevenResidual.activatesTwoSites,Fin.addCases_right] using Ne.symm (B.df l k)) a
  have Mj k a : B.A j k≠M a := Fin.addCases (motive:=fun a=>B.A j k≠M a)
    (fun a=>by simpa only [M,FourteenthLowFamilyLabelsSevenResidual.activatesTwoSites,Fin.addCases_left] using H.jdis k a)
    (fun _=>by simpa only [M,FourteenthLowFamilyLabelsSevenResidual.activatesTwoSites,Fin.addCases_right] using Ne.symm (B.da l j k)) a
  have eY k : dot e (y k)=0 := by
    have yp := projected_polar_from_diverging_anchor (fun t=>Z t C) (fun t=>Z t (B.F k)) gD _ _ K
      (fun _=>le_of_lt (gp _)) gL (P.iv _ (B.dm l)) (yl k)
      (fun t=>P.frame.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 t _ _ (B.dm l) (B.fm k) (B.df l k))
    have xp := normalized_relative_pair_score_nonpositive _ pr (fun t=>Z' t (B.F k)) w (fun _=>1) K 0 1 x (y k)
      (D.external_relative _ (B.fm k) (H.fdis k)) (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>by grind only)
      wL (limit_const 1) (by rw [AwgnFieldToolkit.zero_mul]) xL
      (fun j=>by simpa only [Lean.Grind.Semiring.one_mul] using Lρ _ _ (yl k j))
    have eq : x=(fun j=>(-c)*e j) := by funext j;have H:=anti j;grind only
    rw [eq,dot_scale_left_real] at xp
    have xx : c*(-dot e (y k))≤c*0 := by
      rwa [AwgnFieldToolkit.mul_zero,show c*(-dot e (y k))=(-c)*dot e (y k) from by grind only]
    have pp := positive_scale_le_cancel cp xx
    grind only
  let pj := (P.cov j).pk.rebase ρ rs
  let Qj := pj.asPrepared (fun t=>sp (ρ t))
  let Uj := fun t=>coordinates (fun k=>Z' t (B.A j k)) (pj.α t)
  let Pj := fun t=>orthogonalResidual (fun i=>W t (Qj.p i)) (Qj.hp t) (Uj t)
  let wj := fun t=>compactSiteWeight (fun _ : Fin 1=>Pj t) 0
  have eJ : dot e (P.cov j).pk.val=0 := by
    have Jp := normalized_relative_pair_score_nonpositive _ pr Pj w wj K 0 (P.cov j).pk.weight x (P.cov j).pk.val
      (two_prepared_blocks_relative_score W Z' P.o good s' (fun t=>sp (ρ t)) K P.S A (B.A j) (B.am j)
        H.jdis α pj.α (fun t k=>le_of_lt (pj.ap t k)) pj.am D Qj)
      (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>le_of_lt (compact_weight_positive _ _))
      wL pj.weightL (by rw [AwgnFieldToolkit.zero_mul]) xL pj.valL
    have eq : x=(fun j=>(-c)*e j) := by funext j;have H:=anti j;grind only
    rw [eq,dot_scale_left_real] at Jp
    have xx : c*(-dot e (P.cov j).pk.val)≤c*0 := by
      rwa [AwgnFieldToolkit.mul_zero,show c*(-dot e (P.cov j).pk.val)=(-c)*dot e (P.cov j).pk.val from by grind only]
    have pp := positive_scale_le_cancel cp xx
    have vp := vd j
    rw [dot_comm] at vp
    grind only
  have cRoom i j : ∃ C:R,0≤C ∧ ∃ N,∀ t,N≤t→realAbs (Cal t i j/(g t*α t j))≤C := by
    obtain ⟨C,C0,N,CL⟩ := H.stage.cRoom i j
    exact ⟨C,C0,N,fun t ht=>CL (σ t) (Nat.le_trans ht (AwgnBisection.strict_steps_ge_id σ ss t))⟩
  obtain ⟨u,un⟩ := xn
  have gap := vanishing_to_nonzero_scale_ratio (fun t=>
    orthogonalResidual (W t) (fr.2.2.2.2.2.2.2.1 t) (U t) u) g w (x u) un
    (fun _=>compact_weight_positive _ _) (Lσ _ _ (H.stage.small u)) (xG u)
  have defic := nested_fine_macro_deficit_limit U (fun t=>Z' t C) pr (fun t=>Z' t C) w (fun t=>gD (ρ t)) K x e
    (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>le_of_lt (gp _))
    wL (Lρ _ _ gL) xL (fun j=>Lρ _ _ (P.iv _ (B.dm l) j)) (D.external_relative C (B.dm l) CA)
  have rep : x=(fun j=> -(coordinates V (fun _=>c) j)) := by
    funext j
    simp only [coordinates,V,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero]
    have E := anti j
    grind only
  have old i j ne := (H.stage.hist i j ne).elim
    (fun h=>Or.inl (nested_pair_coarse_along_steps _ _ _ _ _ σ ss h))
    (fun h=>Or.inr (nested_directed_sharp_along_steps _ _ _ _ σ ss h))
  obtain ⟨J,θ,tp,tm,rate,probe,gh,ghp,small,sr,hist,CA',caL,caR⟩ := multistage_regular_fixed_probes_history
    W P.W0 geom.1 (fun i j=>Lρ _ _ (P.WL i j)) E V EI TW Z' P.o good A C1 Mm Mi s' w g K P.H P.Q P.S P.G
    fr K0 (fun t=>sp (ρ t)) (fun t=>H.stage.gp (σ t)) (fun _=>compact_weight_positive _ _)
    gap α Cal (fun t=>H.stage.tp (σ t)) (fun t=>H.stage.tm (σ t)) cRoom x (fun _=>c) (fun _=> -(dot x e))
    (fun _=>cp) rep (fun i j=>Lσ _ _ (H.stage.cL i j)) (fun _ j=>Lρ _ _ (P.iv _ (B.dm l) j))
    (fun _=>Lρ _ _ gL) xG (fun _=>defic) (fun i=>Lσ _ _ (H.stage.sr i)) old
  let η t := t+J
  have et : StrictSteps η := fun t=>Nat.add_lt_add_right (Nat.lt_succ_self t) J
  let τ t := ρ (η t)
  have ts := strict_steps_compose_sequences ρ η rs et
  let stage : ActivatedSimplexGuards P.W Z P.o good s K P.H P.Q P.S P.G P.frame M T :=
    ⟨τ,ts,θ,tp,tm,rate,probe,gh,ghp,small,sr,hist,CA',caL,caR⟩
  refine ⟨⟨stage,Mm,Mi,Mf,Mj,EI,TW,?_,?_,?_⟩⟩
  · intro a k
    exact Fin.addCases (motive:=fun a=>dot (T a) (y k)=0)
      (fun a=>by simpa only [T,FourteenthLowFamilyLabelsSevenResidual.activatesTwoProbes,joinVectors,Fin.addCases_left] using H.pY a k)
      (fun _=>by simpa only [T,FourteenthLowFamilyLabelsSevenResidual.activatesTwoProbes,joinVectors,Fin.addCases_right] using eY k) a
  · intro a
    exact Fin.addCases (motive:=fun a=>dot (T a) (P.cov j).pk.val=0)
      (fun a=>by simpa only [T,FourteenthLowFamilyLabelsSevenResidual.activatesTwoProbes,joinVectors,Fin.addCases_left] using H.pJ a)
      (fun _=>by simpa only [T,FourteenthLowFamilyLabelsSevenResidual.activatesTwoProbes,joinVectors,Fin.addCases_right] using eJ) a
  · intro a k
    exact Fin.addCases (motive:=fun a=>dot (T a) (v (B.A j k))=0)
      (fun a=>by simpa only [T,FourteenthLowFamilyLabelsSevenResidual.activatesTwoProbes,joinVectors,Fin.addCases_left] using H.pTail a k)
      (fun _=>by simpa only [T,FourteenthLowFamilyLabelsSevenResidual.activatesTwoProbes,joinVectors,Fin.addCases_right,dot_comm] using B.ed j k l) a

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
