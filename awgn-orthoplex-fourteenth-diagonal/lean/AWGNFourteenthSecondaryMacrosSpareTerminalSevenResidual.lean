import AWGNFourteenthSecondaryOpposedSupportRoutesSevenResidual
import AWGNHistoryPreparedSingleSpareTerminalSevenResidual
import AWGNPhysicalPairedHistoryFromActualRates
import AWGNThreeSimplexRankOneDoubleClosedFive

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent joinVectors)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

def LowOneGuardInitialActivationSevenResidual.secondOpposedMacros {m n f h : Nat} {base : List (CentroidBlock m)}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    {B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h} {i j : Fin B.q} {d : Fin B.b}
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    {P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l} {y : Fin f→Fin (n+7)→R}
    (H : LowOneGuardInitialActivationSevenResidual B i j d P y) : Prop :=
    ∃ (σ : Nat→Nat) (_ss : StrictSteps σ) (Ω : R) (x : Fin (n+7)→R)
      (D : PreparedBlockCrossBudget (fun t=>P.W (H.stage.σ (σ t))) (fun t=>Z (H.stage.σ (σ t))) P.o
        (fun D=>D∈base) (fun t=>s (H.stage.σ (σ t))) K P.S (B.activatesOneSites i d) (fun t=>H.stage.θ (σ t))),
      let ρ := fun t=>H.stage.σ (σ t)
      let U := fun t=>coordinates (fun u=>Z (ρ t) (B.activatesOneSites i d u)) (H.stage.θ (σ t))
      let pr := fun t=>orthogonalResidual (fun u=>P.W (ρ t) (D.p u)) (D.hp t) (U t)
      let w := fun t=>compactSiteWeight (fun _ : Fin 1=>pr t) 0
      Ω+coordSize x=1 ∧ RealConverges w Ω ∧ (∀ l,RealConverges (fun t=>w t*pr t l) (x l)) ∧
      (∀ l,RealConverges (fun t=>w t*orthogonalResidual (P.W (ρ t)) (P.frame.2.2.2.2.2.2.2.1 (ρ t)) (U t) l) (x l)) ∧
      (∀ a,dot (P.W0 a) x=0) ∧ (∀ a,dot (B.activatesOneProbes i d a) x=0) ∧
      (∀ a : Fin (B.k j),dot (v (B.A j a.succ)) x=0) ∧
      (∀ D,D∈base→(∀ u,D≠B.activatesOneSites i d u)→ω D=0→dot (v D) x≤0) ∧
      let q := (P.cov j).pk.val
      Ω=0 ∧ (P.cov j).pk.weight=0 ∧ ∃ c:R,0<c ∧ ∀ j,x j+c*q j=0

set_option maxHeartbeats 50000000 in
theorem LowOneGuardInitialActivationSevenResidual.secondary_macros_with_spare_terminal {m n f h : Nat} {base : List (CentroidBlock m)}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    {B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h} (hq : B.q=2) (hb : B.b=2) (small : h≤6)
    {i j : Fin B.q} (_ij : i≠j) {d : Fin B.b}
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    {P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l} {y : Fin f→Fin (n+7)→R}
    (H : LowOneGuardInitialActivationSevenResidual B i j d P y) (l : Fin B.b) (dl : d≠l)
    (c0 : R) (c0p : 0<c0) (opp : ∀ u,(P.cov i).pk.val u+c0*v (B.D d) u=0)
    (dep : H.secondOpposedMacros) (K0 : 0≤K) (sp : ∀ t,0<s t)
    (yl : ∀ u l,RealConverges (fun t=>Z t (B.F u) l) (y u l)) :
    OneMacroTerminalSevenResidual base Z B.F (f+h-7) := by
  classical
  obtain ⟨σ,ss,Ω,x,D,xM,wL,xL,xG,xW,xE,xT,pol,Ωz,kz,c,cp,ce⟩ := dep
  have wL := Ωz ▸ wL
  have census := B.last_two_guard_census hq hb small
  have pair := census.2.2.2 j
  let spare := B.D l
  let e := v spare
  let A := B.activatesOneSites i d
  let C := B.A j
  let good := fun D=>D∈base
  let p := fun u=>(P.cov u).pk
  let q := (p j).val
  let E := B.activatesOneProbes i d
  let ρ := fun t=>H.stage.σ (σ t)
  have rs : StrictSteps ρ := strict_steps_compose_sequences H.stage.σ σ H.stage.ss ss
  let Sρ := fun (U : Nat→R) (a : R) (H : RealConverges U a)=>limit_along_strict_steps U a H ρ rs
  let Sσ := fun (U : Nat→R) (a : R) (H : RealConverges U a)=>limit_along_strict_steps U a H σ ss
  let Wρ := fun t=>P.W (ρ t)
  let Zρ := fun t=>Z (ρ t)
  let sρ := fun t=>s (ρ t)
  let fr := physical_mixed_frame_along_strict_steps Z P.W P.o good s K P.H P.Q P.S P.G ρ rs P.frame
  let α := fun t=>H.stage.θ (σ t)
  let Cal := fun t=>H.stage.Cal (σ t)
  let g := fun t=>H.stage.g (σ t)
  let U := fun t=>coordinates (fun u=>Zρ t (A u)) (α t)
  let Pr := fun t=>orthogonalResidual (fun u=>Wρ t (D.p u)) (D.hp t) (U t)
  let G := fun t=>orthogonalResidual (Wρ t) (fr.2.2.2.2.2.2.2.1 t) (U t)
  let κ := fun t=>compactSiteWeight (fun _ : Fin 1=>Pr t) 0
  let PC := (p j).rebase ρ rs
  let QC := PC.asPrepared (fun t=>sp (ρ t))
  let β := PC.α
  let V := fun t=>coordinates (fun u=>Zρ t (C u)) (β t)
  let Vr := fun t=>orthogonalResidual (fun u=>Wρ t (QC.p u)) (QC.hp t) (V t)
  obtain ⟨rates⟩ := (P.cov j).centered P.WL P.frame (B.am j) kz (B.lp j) (B.lm j) (B.lz j) (fun l=>P.iv _ (B.am j l))
  let u := fun t=>rates.w (ρ t)
  have bc : B.k j+1=2 := by rw [pair]
  let idx : Fin (B.k j) := ⟨0,B.kpos j⟩
  let c1 := idx.succ
  let z := v (C c1)
  let I := fun t=>compactSiteWeight (fun _ : Fin 1=>Zρ t (C c1)) 0
  have vz_nz : ∃ j,z j≠0 := by
    apply Classical.byContradiction
    intro none
    let c : Fin (B.k j)→R := fun u=>if u=idx then 1 else 0
    have C0 l : finSum (fun u=>c u*v (C u.succ) l)=0 := by
      have zz : z l=0 := Classical.byContradiction (fun he=>none ⟨l,he⟩)
      have E : (fun u=>c u*v (C u.succ) l)=(fun _=>0) := by
        funext u
        by_cases he : u=idx
        · subst u;change c idx*z l=0;rw [zz,AwgnFieldToolkit.mul_zero]
        · simp only [c,he,ite_false,AwgnFieldToolkit.zero_mul]
      rw [E,AwgnFieldProjection.finSum_zero]
    have impossible := B.tail_independent j c C0 idx
    simp only [c,ite_true] at impossible
    grind only
  have xnz : ∃ l,x l≠0 := by
    obtain ⟨u,nu⟩ := physical_covering_val_nonzero_of_weight_zero (p j) kz
    refine ⟨u,?_⟩
    intro hz
    have E:=ce u
    rw [hz,AwgnFieldToolkit.zero_add] at E
    have T := AwgnFieldToolkit.div_mul_cancel (a:=(1:R)) (show c≠0 by grind only)
    have H := congrArg (fun a:R=>a*(1/c)) E
    change q u≠0 at nu
    grind only
  have pos (x : Fin (n+7)→R) (xn : ∃ u,x u≠0) : 0<dot x x := by
    obtain ⟨u,nu⟩ := xn
    have h := AwgnFieldProjection.dot_self_nonneg x
    apply Classical.byContradiction
    intro e
    exact nu (AwgnFieldProjection.dot_self_eq_zero x (by grind only) u)
  have qp : 0<dot q q := pos q (physical_covering_val_nonzero_of_weight_zero (p j) kz)
  have zp : 0<dot z z := pos z vz_nz
  have qz : dot q z=0 := (dot_comm _ _).trans ((p j).Aval c1)
  have Eq e : dot (E e) q=0 := H.pJ e
  have Ez e : dot (E e) z=0 := H.pTail e c1
  have dis a w : C a≠A w := H.jdis a w
  let AC : Fin (((B.k i+1)+1)+(B.k j+1))→CentroidBlock m := Fin.addCases A C
  have allm w : AC w∈base := Fin.addCases (motive:=fun w=>AC w∈base)
    (fun w=>by simpa only [AC,Fin.addCases_left] using H.mem w)
    (fun w=>by simpa only [AC,Fin.addCases_right] using B.am j w) w
  have alld : Function.Injective AC := fin_join_injective_disjoint A C H.inj (B.ai j)
    (fun a b=>Ne.symm (dis b a))
  have Fd k w : B.F k≠AC w := Fin.addCases (motive:=fun w=>B.F k≠AC w)
    (fun w=>by simpa only [AC,Fin.addCases_left] using H.fdis k w)
    (fun w=>by simpa only [AC,Fin.addCases_right] using B.fa k _ w) w
  have uz : RealConverges u 0 := kz ▸ Sρ _ _ rates.wl
  obtain ⟨a,xa⟩ := xnz
  have gap := vanishing_to_nonzero_scale_ratio (fun t=>G t a) g κ (x a) xa
    (fun t=>compact_weight_positive _ _) (Sσ _ _ (H.stage.small a)) (xG a)
  have rew l : x l= -(c*q l) := by have ee:=ce l;grind only
  have deficit := nested_fine_macro_deficit_limit U V Pr Vr κ u K x q
    (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>le_of_lt (rates.wp _))
    wL uz xL (fun j=>Sρ _ _ (rates.ownMacroL j))
    (two_prepared_blocks_relative_score Wρ Zρ P.o good sρ (fun t=>sp (ρ t)) K P.S A C (B.am j) dis
      α β (fun t a=>le_of_lt (PC.ap t a)) PC.am D QC)
  have br := covered_raw_within_rate (fun t a=>Z t (C a)) (p j).α s (p j).major K K0
    (p j).ap (p j).major0 (p j).majorN
    (fun t u w ne=>P.frame.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 t _ _ (B.am j u) (B.am j w) (fun h=>ne (B.ai j h))) (p j).majorL
  have cRoom ei a : ∃ C:R,0≤C ∧ ∃ N,∀ t,N≤t→realAbs (Cal t ei a/(g t*α t a))≤C := by
    obtain ⟨C,C0,N,CL⟩ := H.stage.cRoom ei a
    exact ⟨C,C0,N,fun t ht=>CL (σ t) (Nat.le_trans ht (AwgnBisection.strict_steps_ge_id σ ss t))⟩
  obtain ⟨J,θ,θp,θm,θrate,probes,gh,Cal',ghp,small',sr',room',CL'⟩ := multistage_card_two_history_retune_from_actual_rates
    bc c1 rfl Wρ E q z H.pInd qp zp qz Eq Ez Zρ P.o good A C allm alld
    sρ κ g u I K P.H P.Q P.S P.G fr (fun t=>sp (ρ t)) (fun t=>H.stage.gp (σ t))
    (fun _=>compact_weight_positive _ _) (fun _=>rates.wp _) (fun _=>compact_weight_positive _ _)
    gap α Cal β (fun t=>H.stage.tp (σ t)) (fun t=>H.stage.tm (σ t)) PC.ap PC.am cRoom c (-(dot x q)) cp
    (fun a b=>Sσ _ _ (H.stage.cL a b)) (fun b=>Sρ _ _ (rates.macroL b)) (fun b=>Sρ _ _ (rates.rawScaledL c1 b))
    (fun b=>by rw [←rew b];exact xG b) deficit
    (Sρ _ _ (rates.fine c1)) (fun a=>Sσ _ _ (H.stage.sr a)) (fun a=>Sρ _ _ (rates.scaleRoom a))
    (fun a b=>Sσ _ _ (H.stage.rate a b)) (fun a b=>Sρ _ _ (br a b))
  let gD := fun t=>compactSiteWeight (fun _ : Fin 1=>Z t spare) 0
  have gDz : RealConverges gD 0 := B.dz l ▸ P.iw _ (B.dm l)
  have gDp t : 0<gD t := compact_weight_positive _ _
  have pe k : dot (p k).val e≤0 := by
    let W := fun t=>coordinates (fun u=>Z t (B.A k u)) ((p k).α t)
    let Q := fun t=>orthogonalResidual (fun u=>P.W t ((p k).p u)) ((p k).h t) (W t)
    let w := fun t=>compactSiteWeight (fun _ : Fin 1=>Q t) 0
    exact normalized_relative_pair_score_nonpositive _ Q (fun t=>Z t spare) w gD K (p k).weight 0 (p k).val e
      (covering_simplex_external_relative (p k) _ (B.dm l) (B.da l k))
      (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>le_of_lt (gDp _)) (p k).weightL gDz
      (by rw [AwgnFieldToolkit.mul_zero]) (p k).valL (P.iv _ (B.dm l))
  have dorth : dot (v (B.D d)) e=0 := by
    have eq : (p i).val=(fun u=>(-c0)*v (B.D d) u) := by funext a;have L:=opp a;grind only
    have H := pe i
    rw [eq,dot_scale_left_real] at H
    have HH : c0*(-dot (v (B.D d)) e)≤c0*0 := by
      rw [AwgnFieldToolkit.mul_zero,show c0*(-dot (v (B.D d)) e)=(-c0)*dot (v (B.D d)) e by grind only]
      exact H
    have T := positive_scale_le_cancel c0p HH
    have B := B.doff d l dl
    grind only
  have Ee a : dot (E a) e=0 := Fin.addCases (motive:=fun a=>dot (E a) e=0)
    (fun a=>by simpa only [E,FourteenthLowFamilyLabelsSevenResidual.activatesOneProbes,joinVectors,Fin.addCases_left] using B.ed i a.succ l)
    (fun _=>by simpa only [E,FourteenthLowFamilyLabelsSevenResidual.activatesOneProbes,joinVectors,Fin.addCases_right] using dorth) a
  let η := fun t=>t+J
  have es : StrictSteps η := fun t=>Nat.add_lt_add_right (Nat.lt_succ_self t) J
  let τ := fun t=>ρ (η t)
  have ts := strict_steps_compose_sequences ρ η rs es
  let Sτ := fun (U : Nat→R) (a : R) (H : RealConverges U a)=>limit_along_strict_steps U a H τ ts
  let fr' := physical_mixed_frame_along_strict_steps Z P.W P.o good s K P.H P.Q P.S P.G τ ts P.frame
  let QV : Fin 2→Fin (n+7)→R := Fin.cases q (fun _=>z)
  let Head := joinVectors E QV
  have HV : CoordinateIndependent Head := AwgnFieldProjection.independent_orthogonal_join _ _ H.pInd
    (independent_orthogonal_cons q (fun _ : Fin 1=>z) qp (one_row_independent_of_positive z zp) (fun _=>qz))
    (fun i j=>Fin.cases (motive:=fun j=>dot (E i) (QV j)=0) (Eq i) (fun _=>Ez i) j)
  have geom := physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o good s K P.H P.Q P.S P.G P.frame
  have zn w : dot (P.W0 w) z=0 := geom.2.1 _ (B.am j c1) _ _
    (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>compact_weight_profile_mass _ _) (P.iv _ (B.am j c1)) w
  have Hn w l : dot (P.W0 w) (Head l)=0 := Fin.addCases (motive:=fun l=>dot (P.W0 w) (Head l)=0)
    (fun l=>by simpa only [Head,joinVectors,Fin.addCases_left] using H.pW w l)
    (fun l=>by
      simp only [Head,joinVectors,Fin.addCases_right]
      exact Fin.cases (motive:=fun l=>dot (P.W0 w) (QV l)=0) ((p j).Wval w) (fun _=>zn w) l) l
  have tailY u : dot z (y u)=0 := positive_dependency_polar_is_orthogonal (fun a=>v (C a)) (B.l j) (B.lp j) (B.lz j) (y u)
    (fun a=>projected_polar_from_diverging_anchor (fun t=>Z t (C a)) (fun t=>Z t (B.F u))
      (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t (C a)) 0) _ _ K
      (fun _=>le_of_lt (compact_weight_positive _ _)) (by simpa only [C,B.az] using P.iw _ (B.am j a))
      (P.iv _ (B.am j a)) (yl u)
      (fun t=>P.frame.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 t _ _ (B.am j a) (B.fm u) (Ne.symm (B.fa u j a)))) c1
  have sA a : spare≠A a := Fin.addCases (motive:=fun a=>spare≠A a)
    (fun a=>by simpa only [A,FourteenthLowFamilyLabelsSevenResidual.activatesOneSites,Fin.addCases_left] using B.da l i a)
    (fun _=>by simpa only [A,FourteenthLowFamilyLabelsSevenResidual.activatesOneSites,Fin.addCases_right,spare] using
      (show B.D l≠B.D d from fun e=>dl (B.di e.symm))) a
  have xep : dot e x≤0 := pol _ (B.dm l) sA (B.dz l)
  have eqe : dot q e=0 := by
    have eq : x=(fun j=>(-c)*q j) := by funext j;have H:=ce j;grind only
    rw [eq,dot_scale_right_real,dot_comm e q] at xep
    have A : c*(-dot q e)≤c*0 := by
      rwa [AwgnFieldToolkit.mul_zero,show c*(-dot q e)=(-c)*dot q e from by grind only]
    have T := positive_scale_le_cancel cp A
    have L := pe j
    change dot q e≤0 at L
    grind only
  have H_e a : dot (Head a) e=0 := Fin.addCases (motive:=fun a=>dot (Head a) e=0)
    (fun a=>by simpa only [Head,joinVectors,Fin.addCases_left] using Ee a)
    (fun a=>by
      simp only [Head,joinVectors,Fin.addCases_right]
      exact Fin.cases (motive:=fun a=>dot (QV a) e=0) eqe (fun _=>B.ed j c1 l) a) a
  have xp u : dot x (y u)≤0 :=
    normalized_relative_pair_score_nonpositive _ Pr (fun t=>Zρ t (B.F u)) κ (fun _=>1) K 0 1 x (y u)
      (D.external_relative _ (B.fm u) (H.fdis u)) (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>by grind only)
      wL (limit_const 1) (by rw [AwgnFieldToolkit.zero_mul]) xL
      (fun j=>by simpa only [Lean.Grind.Semiring.one_mul] using Sρ _ _ (yl u j))
  have qp' k : dot q (y k)≤0 :=
    normalized_relative_pair_score_nonpositive _ Vr (fun t=>Zρ t (B.F k)) u (fun _=>1) K 0 1 q (y k)
      (QC.external_relative _ (B.fm k) (B.fa k j)) (fun _=>le_of_lt (rates.wp _)) (fun _=>by grind only)
      uz (limit_const 1) (by rw [AwgnFieldToolkit.zero_mul]) (fun j=>Sρ _ _ (rates.ownMacroL j))
      (fun j=>by simpa only [Lean.Grind.Semiring.one_mul] using Sρ _ _ (yl k j))
  have yQ k : dot q (y k)=0 := by
    have eq : x=(fun j=>(-c)*q j) := by funext j;have H:=ce j;grind only
    have T := xp k
    rw [eq,dot_scale_left_real] at T
    have A : c*(-dot q (y k))≤c*0 := by
      rwa [AwgnFieldToolkit.mul_zero,show c*(-dot q (y k))=(-c)*dot q (y k) from by grind only]
    have T := positive_scale_le_cancel cp A
    have Q := qp' k
    grind only
  have Hy a k : dot (Head a) (y k)=0 := Fin.addCases (motive:=fun a=>dot (Head a) (y k)=0)
    (fun a=>by simpa only [Head,joinVectors,Fin.addCases_left] using H.pY a k)
    (fun a=>by
      simp only [Head,joinVectors,Fin.addCases_right]
      exact Fin.cases (motive:=fun a=>dot (QV a) (y k)=0) (yQ k) (fun _=>tailY k) a) a
  have dm a : spare≠AC a := Fin.addCases (motive:=fun a=>spare≠AC a)
    (fun a=>by simpa only [AC,Fin.addCases_left] using sA a)
    (fun a=>by simpa only [AC,Fin.addCases_right] using B.da l j a) a
  have ent : ∃ a,e a≠0 := by
    apply Classical.byContradiction
    intro no
    let c : Fin B.b→R := fun u=>if u=l then 1 else 0
    have zz a : finSum (fun u=>c u*v (B.D u) a)=0 := by
      have H : (fun u=>c u*v (B.D u) a)=(fun _=>0) := by
        funext u
        by_cases uu : u=l
        · subst u
          have ee : e a=0 := Classical.byContradiction (fun nn=>no ⟨a,nn⟩)
          change c l*e a=0
          rw [ee,AwgnFieldToolkit.mul_zero]
        · simp only [c,uu,ite_false,AwgnFieldToolkit.zero_mul]
      rw [H,AwgnFieldProjection.finSum_zero]
    have E := B.dd c zz l
    simp only [c,ite_true] at E
    grind only
  have geomSize : ((B.k i+1)+2)+2+1=7 := by have h:=census.2.2.2 i;omega
  have key : 1+f-2=f+h-7 := by have H:=census.1;omega
  rw [←key]
  exact history_prepared_single_spare_terminalSevenResidual P.W P.W0 P.WL Z P.o s K P.H P.Q P.S P.G P.frame
    P.iw P.iv AC (by omega) allm alld spare (B.dm l) dm (B.dz l) B.F B.fm Fd (B.df l)
    Head HV Hn H_e (one_row_independent_of_positive e (pos e ent)) y yl Hy sp geomSize
    τ ts θ θp θm θrate probes gh Cal' ghp small' sr' room' CL'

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
